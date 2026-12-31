module
public import Proofs.CapProject.Derivative
public import Mathlib.Topology.MetricSpace.Thickening

/-! A uniform inverse radius at the outer edge of the disk and contraction in a neighborhood of each center. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

lemma convex_disk (I : ℝ) : Convex ℝ {Z : Pt | action Z ≤ I} := by
  intro x hx y hy a b ha hb hab
  change action (a • x + b • y) ≤ I
  have he : action (a • x + b • y) = a*action x + b*action y - a*b*action (x-y) := by
    rw [show b = 1-a by linarith only [hab]]
    simp only [action,dot2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  refine (sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (PhaseDisk.act _))).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

lemma margin (hi : I₁ < I) :
    ∃ R > 0, ∀ X, action X ≤ I₁ → ∀ Y ∈ Metric.closedBall X R, action Y < I := by
  have ho := isOpen_lt (continuous_iff_continuousAt.mpr fun X => (PhaseDisk.act_analytic X).continuousAt)
    (continuous_const (y:=I))
  obtain ⟨R,hR,hb⟩ := (compact_disk I₁).exists_cthickening_subset_open ho
    (fun _ hx => lt_of_le_of_lt hx hi)
  exact ⟨R,hR,fun X hx _ hy => hb (Metric.closedBall_subset_cthickening hx R hy)⟩

lemma Control.lipschitz (hc : Control d h C) (y : ℝ) (hx : action X ≤ I₀) (hy : action Y ≤ I₀) :
    ‖sheet d h (1,y,X) - sheet d h (1,y,Y)‖ ≤ 2*C*‖X-Y‖ := by
  refine (convex_disk I₀).norm_image_sub_le_of_norm_fderiv_le
    (f:=fun z => sheet d h (1,y,z)) (𝕜:=ℝ)
    (fun z hz => (slice_reg hc.valid hz y).differentiableAt (by simp)) ?_ hy hx
  intro z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two hc.pos.le) fun v => ?_
  rw [slice_d hc.valid hz]
  exact hc.column (CapEmbed.in_zone y hz) v

lemma Control.inside (hc : Control d h C) (hx : action X ≤ I₀) (hy : action Y ≤ I₀)
    (hu : ‖U - sheet d h (1,y,X)‖ ≤ e) (ht : Y ∈ Metric.closedBall X R) :
    ‖U - sheet d h (1,y,Y)‖ ≤ e + 2*C*R := by
  have he : ‖X-Y‖ ≤ R := by rw [← dist_eq_norm,dist_comm]; exact ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (sheet d h (1,y,X)) _).trans
    (add_le_add hu ((hc.lipschitz y hx hy).trans
      (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two hc.pos.le))))

lemma Control.near (hc : Control d h C) (hx : action X ≤ I₀)
    (hu : ‖U - sheet d h (1,y,X)‖ ≤ e) (ht : e + 2*C*R ≤ radius C)
    (hz : action Z ≤ I₀) (hs : Z ∈ Metric.closedBall X R) (hw : action w ≤ I₀)
    (hr : w ∈ Metric.closedBall X R) :
    ‖update d h y U w - update d h y U Z‖ ≤ (1/2:ℝ)*‖w-Z‖ :=
  ((convex_disk I₀).inter (convex_closedBall X R)).norm_image_sub_le_of_norm_fderiv_le
    (s:={Z : Pt | action Z ≤ I₀} ∩ Metric.closedBall X R) (f:=update d h y U) (𝕜:=ℝ) (fun _ hv => (update_reg hc.valid hv.1 y U).differentiableAt (by simp))
    (fun _ hv => hc.contracts hv.1 ((hc.inside hx hv.1 hu hv.2).trans ht)) ⟨hz,hs⟩ ⟨hw,hr⟩

end Tangential.CapProject
