module
public import Proofs.PhaseModel.Forcing

/-! Normalization and first variation of the action in profile coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseModel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial PhaseSolve
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ} {u v w : Data}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hu : DiskDomain c U)

include h hu

lemma mass (hp : p ∈ U) :
    mean (theta (primary b)) (theta (primary b)) p = inertia c p.2.2 := by
  have hf := primary_family b h hu
  have he := mean_angular hu.stable hf (angular_family hf) hp
  rw [eq_neg_of_add_eq_zero_left he,
    mean_load hu.stable hf (angular_family (angular_family hf)) b hp,primary_load b h hu hp,
    inertia_eq b h (hu.small _ hp),Frame.kinetic,angular_load b h hu hp,real_inner_smul_right]
  conv_rhs => rw [← b.lines.critical_period]
  have := b.lines.kStar_pos
  have := b.pos
  field_simp

lemma flux (hp : p ∈ U) :
    frequency c p * mean (theta (primary b)) (theta (primary b)) p = action p.2.2 := by
  rw [mass b h hu hp,inertia,frequency,mul_div_cancel₀ _ (PhaseRadial.k_pos h (hu.small _ hp)).ne']

lemma linear_flux (hy : Cov b U Y) (hv : Family U (view b Y)) (hp : p ∈ U) :
    Q b p.2.2 (Y p) = 2*frequency c p * mean (theta (primary b)) (theta (view b Y)) p := by
  have hf := angular_family (primary_family b h hu)
  have he := mean_angular hu.stable hf hv hp
  rw [eq_neg_of_add_eq_zero_right he,
    mean_load hu.stable (angular_family hf) hv b hp,load_view b hu.stable hy hv hp,
    Q,forcing_load b h hu hp,real_inner_smul_left]
  ring

lemma sources (hv : Family U v) (hm : Target U m)
    (he : ∀ p ∈ U, 0 < action p.2.2 → mean v (theta (primary b)) p = 0) :
    Sources b U (load c v) m :=
  ⟨load_cov b hu.stable hv,hm,fun p hp hz => orthogonal b h hu hv hp (he p hp hz)⟩

end Tangential.PhaseModel
