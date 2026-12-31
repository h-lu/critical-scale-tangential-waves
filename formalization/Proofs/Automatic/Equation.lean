module
public import Proofs.UpperFull

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {f w P : Field} {r : ℝ}

lemma smooth_form (d : Domain S) (hf : ContDiffOn ℝ ∞ f (closure S)) : HOne S (jet f) := by
  refine ⟨smooth_weak d.opened ((hf.mono subset_closure).of_le (by simp)),d.mass hf.continuousOn,
    (d.mass (smooth_part d (1,0) hf).continuousOn).ae_eq ?_,
    (d.mass (smooth_part d (0,1) hf).continuousOn).ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx using part_x d hf hx
  filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx using part_y d hf hx

/-- The normalized physical deficit with diffusion length r. -/
structure State (S : Set Pt) (r : ℝ) (P w : Field) : Prop where
  dom : Domain S
  radius : 0 < r
  smooth : ContDiffOn ℝ ∞ w (closure S)
  potential : ContinuousOn P (closure S)
  wall : Neumann S w
  pos : ∀ x ∈ closure S, 0 < w x
  unit : ∀ x ∈ closure S, w x ≤ 1
  nonneg : ∀ x ∈ closure S, 0 ≤ P x
  pde : ∀ x ∈ S, r^2 * lap w x = (P x - w x)*w x

namespace State
variable (s : State S r P w)
include s

lemma continuous : ContinuousOn w (closure S) := s.smooth.continuousOn

lemma reg {x} (hx : x ∈ S) : ContDiffAt ℝ ∞ w x :=
  s.smooth.contDiffAt (mem_of_superset (s.dom.opened.mem_nhds hx) subset_closure)

lemma weak : equation S (jet w) (fun x => (w x-P x)*w x/r^2) := by
  refine (s.dom.classical_weak (classical_of_smooth s.smooth) s.wall
    (((s.continuous.sub s.potential).mul s.continuous).div_const _) ?_).2
  intro x hx
  rw [eq_div_iff (sq_pos_of_pos s.radius).ne',Pi.mul_apply,Pi.sub_apply]
  linarith only [s.pde x hx]

lemma test (hf : ContDiffOn ℝ ∞ f (closure S)) :
    (∫ x in S, r^2*(dx w x * dx f x + dy w x * dy f x)) =
      ∫ x in S, (w x-P x)*w x*f x := by
  have h₁ := smooth_form s.dom s.smooth
  have h₂ := smooth_form s.dom hf
  have hx := h₁.2.2.1.integrable_mul h₂.2.2.1
  have hy := h₁.2.2.2.integrable_mul h₂.2.2.2
  erw [integral_const_mul,integral_add hx hy,s.weak _ h₂,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change r^2*((w x-P x)*w x/r^2*f x) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (sq_pos_of_pos s.radius).ne']

end State

end Tangential.Wall.Automatic
