module
public import Proofs.CylStrip.Local

/-! Translation after localization to a fixed strip. The parameter is two dimensional. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

def push (f : Field) (t : Pt) : Field := fun p => f (p+t)

lemma push_x (f : Field) (t : Pt) : dx (push f t) = push (dx f) t := by
  funext p
  exact deriv_comp_add_const (fun r => f (r,p.2+t.2)) t.1 p.1

lemma push_y (f : Field) (t : Pt) : dy (push f t) = push (dy f) t := by
  funext p
  exact deriv_comp_add_const (fun r => f (p.1+t.1,r)) t.2 p.2

lemma Smooth.push (hf : Smooth T f) (t : Pt) : Smooth T (CylStrip.push f t) := by
  refine ⟨hf.reg.comp (f:=fun p => p+t) (by fun_prop),?_⟩
  funext p
  change f (p.1+t.1,p.2+T+t.2) = _
  rw [add_right_comm]
  exact congrFun hf.per (p+t)

def Strip.pack (hf : Strip T R f) : SupField :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.reg.continuous
    hf.bounded.choose fun p => by
      rw [Real.norm_eq_abs]
      exact hf.bounded.choose_spec.2 p

lemma Strip.pack_eq (hf : Strip T R f) : (hf.pack : Field) = f := rfl

def localize (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) : SupField :=
  (hχ.mul (hf.push t)).pack

lemma localize_apply (hχ : Strip T R χ) (hf : Smooth T f) (t p : Pt) :
    localize hχ hf t p = χ p * f (p+t) := rfl

lemma uniform (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in 𝓝 t, ∀ p : Pt, ‖localize hχ hf q p - localize hχ hf t p‖ ≤ ε := by
  have hK : IsCompact (Icc (-R) R ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hh : ∀ᶠ q in 𝓝 t, ∀ p ∈ Icc (-R) R ×ˢ Icc 0 T,
      ‖localize hχ hf q p - localize hχ hf t p‖ ≤ ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro p _
    have hc : Continuous (fun z : Pt × Pt => ‖χ z.2 * f (z.2 + z.1) - χ z.2 * f (z.2 + t)‖) := by
      exact (((hχ.reg.continuous.comp continuous_snd).mul
        (hf.reg.continuous.comp (continuous_snd.add continuous_fst))).sub
        ((hχ.reg.continuous.comp continuous_snd).mul
          (hf.reg.continuous.comp (continuous_snd.add continuous_const)))).norm
    exact hc.continuousAt.eventually (ge_mem_nhds (by simpa))
  filter_upwards [hh] with q h p
  rcases le_or_gt |p.1| R with hp|hp
  · have he' : Period ((localize hχ hf q:Field) - (localize hχ hf t:Field)) T :=
      congrArg₂ (·-·) (hχ.mul (hf.push q)).per (hχ.mul (hf.push t)).per
    obtain ⟨r,hr,heq⟩ := representative he' hχ.pos p
    rw [Pi.sub_apply,Pi.sub_apply] at heq
    rw [heq]
    exact h _ ⟨abs_le.mp hp,hr⟩
  simp only [localize_apply,hχ.off p hp,zero_mul,sub_zero,norm_zero,he.le]

lemma local_cont (hχ : Strip T R χ) (hf : Smooth T f) :
    Continuous (localize hχ hf) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform hχ hf t (half_pos hε)] with q h
  rw [dist_eq_norm]
  exact ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr h).trans_lt
    (half_lt_self hε)

end Tangential.CylStrip
