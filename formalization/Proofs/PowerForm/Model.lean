module
public import Proofs.PowerForm.Energy

/-! Coercivity of the shifted frozen form with the physical length normalization. -/
@[expose] public noncomputable section
namespace Tangential.PowerForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest PowerSpace
open scoped RealInnerProductSpace

variable {c : Cells} {W V f g R : Field} {ρ k a b : ℝ} {p q : Line}

variable {d : ℝ}

structure Model (c : Cells) (W R : Field) (ρ k d : ℝ) : Prop where
  planar : c.Planar
  matched : Matched (c.U W)
  axis : Direction c W R
  pos : 0 < ρ
  shift : 0 < k
  gap : k < d
  lower : ∀ x, 1 ≤ ρ^2 * potential c W x + k

namespace Model
variable (e : Model c W R ρ k d)

lemma moderate (e : Model c W R ρ k d) : Moderate (potential c W) :=
  (ModeWeak.coefficients e.planar e.matched e.axis).1

lemma rapid (e : Model c W R ρ k d) : Good R :=
  (ModeWeak.coefficients e.planar e.matched e.axis).2

abbrev A (e : Model c W R ρ k d) : Form D := shifted e.moderate ρ k

lemma potential_bound (u : D) :
    mass u u ≤ ρ^2 * mass (multiply e.moderate u) u + k * mass u u := by
  have hi : Integrable (fun x => potential c W x*u.val x*u.val x) :=
    (l2 (multiply e.moderate u)).integrable_mul (l2 u)
  have hj : Integrable (fun x => u.val x*u.val x) := (l2 u).integrable_mul (l2 u)
  change (∫ x, u.val x*u.val x) ≤ ρ^2*(∫ x, potential c W x*u.val x*u.val x) +
    k*(∫ x, u.val x*u.val x)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  apply integral_mono hj ((hi.const_mul _).add (hj.const_mul _))
  intro x
  change u.val x*u.val x ≤ ρ^2*(potential c W x*u.val x*u.val x) + k*(u.val x*u.val x)
  linarith only [mul_le_mul_of_nonneg_right (e.lower x) (mul_self_nonneg (u.val x))]

lemma controls (u : D) :
    ρ^2 * (mass (xMap u) (xMap u) + mass (yMap u) (yMap u)) + mass u u ≤ e.A u u := by
  rw [A,shifted_apply,energy_apply]
  linarith only [e.potential_bound u]

lemma dominates (u : D) : mass u u ≤ e.A u u :=
  le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (add_nonneg
    (mass_metric.nonneg _) (mass_metric.nonneg _)))) (e.controls u)

lemma metric : PowerSpace.Metric e.A := by
  refine ⟨fun u v => ?_,fun u => (mass_metric.nonneg _).trans (e.dominates u),fun u h =>
    mass_metric.definite u (le_antisymm ((e.dominates u).trans_eq h) (mass_metric.nonneg u))⟩
  rw [A,shifted_apply,shifted_apply,energy_symm,mass_metric.symm]

lemma norm (u : D) : length mass u ≤ length e.A u := mass_le e.dominates _

lemma norm_x (u : D) : ρ * length mass (xMap u) ≤ length e.A u := by
  have he : ρ^2 * mass (xMap u) (xMap u) ≤ e.A u u :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_metric.nonneg (yMap u)))
      (sq_nonneg ρ)).trans ((le_add_of_nonneg_right (mass_metric.nonneg u)).trans (e.controls u))
  simpa only [Real.sqrt_sq e.pos.le] using sqrt_scale (sq_nonneg _) he

lemma norm_y (u : D) : ρ * length mass (yMap u) ≤ length e.A u := by
  have he : ρ^2 * mass (yMap u) (yMap u) ≤ e.A u u :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mass_metric.nonneg (xMap u)))
      (sq_nonneg ρ)).trans ((le_add_of_nonneg_right (mass_metric.nonneg u)).trans (e.controls u))
  simpa only [Real.sqrt_sq e.pos.le] using sqrt_scale (sq_nonneg _) he

end Model

end Tangential.PowerForm
