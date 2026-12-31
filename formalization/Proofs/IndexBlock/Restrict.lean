module
public import Proofs.IndexBlock.Push

/-! Normal restriction of smooth functions without imposing either boundary condition at the section ends. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

structure Chop (D R T ε : ℝ) (χ ζ : Line) : Prop where
  window : Window (-(2*R)) (2*R) R ε χ
  inside : 2*R < D
  tang : compactLine ζ
  one : ∀ t ∈ Ioo 0 T, ∀ᶠ z in 𝓝 t, ζ z = 1

namespace Chop

variable {D : ℝ} (H : Chop D R T ε χ ζ)

lemma exists_chop (hw : Window (-(2*R)) (2*R) R ε χ) (hd : 2*R < D) (T : ℝ) :
    ∃ ζ, Chop D R T ε χ ζ := by
  obtain ⟨ζ,hζ,h⟩ := Wall.cut_exists isOpen_univ (isCompact_Icc (a:=(0:ℝ)) (b:=T)) (subset_univ _)
  exact ⟨ζ,hw,hd,⟨hζ.smooth,hζ.compact⟩,fun t ht => h t (Ioo_subset_Icc_self ht)⟩

include H

lemma off (hx : 2*R ≤ |x.1|) (f : Field) :
    tensor χ ζ*f =ᶠ[𝓝 x] fun _ => 0 := by
  have hh := H.window.off x.1 (fun h => hx.not_gt (abs_lt.mpr h))
  filter_upwards [hh.comp_tendsto (continuous_fst.continuousAt (x:=x))] with p hp
  simp [tensor,show χ p.1 = 0 from hp]

lemma test (hf : ContDiffOn ℝ ∞ f (band D)) : testOn univ (tensor χ ζ*f) := by
  have ht := tensor_test ⟨H.window.reg,H.window.compact⟩ H.tang
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),ht.2.1.mul_right,subset_univ _⟩
  rcases lt_or_ge |x.1| (2*R) with hx|hx
  · exact ht.1.contDiffAt.mul (hf.contDiffAt ((band_open D).mem_nhds (hx.trans H.inside)))
  exact contDiffAt_const.congr_of_eventuallyEq (H.off hx f)

lemma strip (hf : ContDiffOn ℝ ∞ f (band D)) :
    StripTest (slab T) (jet (tensor χ ζ*f)) := by
  have ht := H.test hf
  have h := PowerForm.form (PowerForm.compact ht.1 ht.2.1)
  exact EvenGap.restrict_test isOpen_univ (Ends.slab_o _) (subset_univ _) ⟨h.1,h.2.1⟩

lemma linear :
    ∃ J : Field →ₗ[ℝ] Jet, ∀ f, ContDiffOn ℝ ∞ f (band D) → J f = jet (tensor χ ζ*f) := by
  let S : Submodule ℝ Field :=
    { carrier := {f | ContDiffOn ℝ ∞ f (band D)}
      zero_mem' := contDiffOn_const
      add_mem' := fun {_ _} hf hg => ContDiffOn.add hf hg
      smul_mem' := fun a _ hf => ContDiffOn.const_smul a hf }
  let j : S →ₗ[ℝ] Jet :=
    { toFun := fun f => jet (tensor χ ζ * f.val)
      map_add' := by
        intro u v
        change jet (tensor χ ζ * (u.val+v.val)) = _
        rw [mul_add,jet_add ((H.test u.property).1.differentiable (by simp))
          ((H.test v.property).1.differentiable (by simp))]
      map_smul' := by
        intro a f
        change jet (tensor χ ζ * (a • f.val)) = _
        rw [mul_smul_comm,jet_smul]
        rfl }
  obtain ⟨J,hJ⟩ := j.exists_extend
  exact ⟨J,fun f hf => DFunLike.congr_fun hJ (⟨f,hf⟩ : S)⟩

lemma local_eq (hf : ContDiffOn ℝ ∞ f (band D)) (hx : x ∈ rect D 0 T) :
    (tensor χ ζ*f) x = χ x.1 * f x ∧
    dx (tensor χ ζ*f) x = χ x.1 * dx f x + deriv χ x.1 * f x ∧
    dy (tensor χ ζ*f) x = χ x.1 * dy f x := by
  have he : tensor χ ζ*f =ᶠ[𝓝 x] liftLine χ*f := by
    filter_upwards [(continuous_snd.continuousAt (x:=x)).eventually (H.one _ hx.2)] with p hp
    simp [tensor,liftLine,show ζ p.2 = 1 from hp]
  have hd := (hf.contDiffAt ((band_open D).mem_nhds hx.1)).differentiableAt (by simp)
  have hb := hd.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have h₁ : HasDerivAt (fun t => f (t,x.2)) (dx f x) x.1 := by
    rw [dx_eq hd]
    exact hb
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · rw [(TubeLap.dx_congr he).eq_of_nhds,add_comm]
    exact (((H.window.reg.differentiable (by simp) _).hasDerivAt).mul h₁).deriv
  rw [(TubeLap.dy_congr he).eq_of_nhds]
  exact deriv_const_mul_field (v:=fun t => f (x.1,t)) (χ x.1)

end Chop

end Tangential.IndexBlock
