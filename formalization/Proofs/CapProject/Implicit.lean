module
public import Proofs.CapProject.Project

/-! Local smooth dependence of the two implicit coordinates on time. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

lemma graph {G : ℝ × Pt → Pt} (hg : ContDiffAt ℝ ∞ G (t,z)) (he : G (t,z) = 0)
    (hc : ‖fderiv ℝ (fun x => x + G (t,x)) z‖ ≤ 1/2) :
    ∃ f : ℝ → Pt, ContDiffAt ℝ ∞ f t ∧ f t = z ∧ ∀ᶠ r in 𝓝 t, G (r,f r) = 0 := by
  let M := fderiv ℝ G (t,z)
  let L := (ContinuousLinearMap.fst ℝ ℝ Pt).prod M
  let D := fun x : ℝ × Pt => (x.1,G x)
  have hr : ContDiffAt ℝ ∞ D (t,z) := contDiffAt_fst.prodMk hg
  have hd : HasFDerivAt D L (t,z) :=
    hasFDerivAt_fst.prodMk ((hg.differentiableAt (by simp)).hasFDerivAt)
  have hf : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,x⟩ ha
    have h₁ : a = 0 := congrArg Prod.fst ha
    subst a
    have h₂ : M (0,x) = 0 := congrArg Prod.snd ha
    have hu := (hasFDerivAt_id z (𝕜:=ℝ)).add
      (((hg.differentiableAt (by simp)).hasFDerivAt).comp z
        ((hasFDerivAt_const t z (𝕜:=ℝ)).prodMk (hasFDerivAt_id z)))
    have hx := ContinuousLinearMap.le_of_opNorm_le _ hc x
    change ‖fderiv ℝ (id + G ∘ Prod.mk t) z x‖ ≤ _ at hx
    rw [hu.fderiv] at hx
    change ‖x + M (0,x)‖ ≤ _ at hx
    rw [h₂,add_zero] at hx
    exact Prod.ext rfl (norm_le_zero_iff.mp (by linarith))
  have hs := (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hf
  let T := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hf)
    (LinearMap.range_eq_top.mpr hs)
  have hd' : HasFDerivAt D T.toContinuousLinearMap (t,z) := hd
  let E := hr.toOpenPartialHomeomorph D hd' (by simp)
  have hE : ⇑E = D := hr.toOpenPartialHomeomorph_coe hd' (by simp)
  have hx : (t,z) ∈ E.source := hr.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have hD : D (t,z) = (t,0) := Prod.ext rfl he
  have ht : (t,(0:Pt)) ∈ E.target := by rw [← hD,← hE]; exact E.map_source hx
  have hi : E.symm (t,0) = (t,z) := by rw [← hD,← hE]; exact E.left_inv hx
  have hu : ContDiffAt ℝ ∞ E.symm (t,0) :=
    E.contDiffAt_symm (f₀':=T) ht (by rw [hE,hi]; exact hd') (by rw [hE,hi]; exact hr)
  have hw : ContDiffAt ℝ ∞ (fun r : ℝ => (r,(0:Pt))) t := by fun_prop
  refine ⟨fun r => (E.symm (r,0)).2,(hu.comp t hw).snd,congrArg Prod.snd hi,?_⟩
  filter_upwards [hw.continuousAt.eventually (E.open_target.mem_nhds ht)] with r hr
  have ha := E.right_inv hr
  rw [hE] at ha
  have h₁ : (E.symm (r,0)).1 = r := congrArg Prod.fst ha
  rw [show (r,(E.symm (r,0)).2) = E.symm (r,0) from Prod.ext h₁.symm rfl]
  exact congrArg Prod.snd ha

lemma smooth {S : ℝ → Space} {Z : ℝ → Pt}
    (hc : Control d h C) (hu : Unique d h r) (hr : r ≤ radius C)
    (hs : ContDiff ℝ ∞ S) (hz : ∀ t, action (Z t) < I₀)
    (he : ∀ t, ‖S t-sheet d h (1,h*t,Z t)‖ < r)
    (hf : ∀ t, constraint d h (1,h*t,Z t) (S t) = 0) : ContDiff ℝ ∞ Z := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  let L := fun x : ℝ × Pt => ((1,h*x.1,x.2) : Point)
  let G := fun x : ℝ × Pt => constraint d h (L x) (S x.1)
  have hp := CapEmbed.in_zone (h*t) (hz t).le
  have hg : ContDiffAt ℝ ∞ G (t,Z t) := constraint_reg (F:=L) (G:=S ∘ Prod.fst)
    hc.valid hp (by unfold L; fun_prop) (hs.comp contDiff_fst).contDiffAt
  obtain ⟨f,hd,hv,ht⟩ := graph (G:=G) hg (hf t) (hc.contracts (U:=S t) (y:=h*t) (hz t).le ((he t).le.trans hr))
  have hh : ContDiffAt ℝ ∞ (fun s => ((1,h*s,f s) : Point)) t :=
    contDiffAt_const.prodMk ((contDiffAt_const.mul contDiffAt_id).prodMk hd)
  have h₁ := ((PhaseDisk.act_analytic (f t)).continuousAt.comp hd.continuousAt).eventually
    (gt_mem_nhds (show action (f t) < I₀ by rw [hv]; exact hz t))
  have h₂ : ContinuousAt (fun s => ‖S s - sheet d h (1,h*s,f s)‖) t :=
    (hs.continuous.continuousAt.sub ((sheet_reg hc.valid
      (CapEmbed.in_zone (h*t) (Z:=f t) (by rw [hv]; exact (hz t).le))).continuousAt.comp
        (f:=fun s => ((1,h*s,f s) : Point)) hh.continuousAt)).norm
  apply hd.congr_of_eventuallyEq
  filter_upwards [ht,h₁,h₂.eventually (gt_mem_nhds (by dsimp; rw [hv]; exact he t))]
    with s h₁ h₂ h₃
  exact hu (h*s) (S s) (f s) (Z s) (le_of_lt h₂) (hz s).le (le_of_lt h₃) (he s).le h₁ (hf s)

end Tangential.CapProject
