module
public import Proofs.Counts.Limit

/-! Vanishing of nonnegative-potential L² kernel modes by applying
second-order testing to the squared field. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

theorem CellKernel.eq_zero_of_positive {U v : Field} {t : Option ℝ}
    (hv : CellKernel t U v) {a : ℝ} (ha : 0 < a) (hu : ∀ x, a ≤ 2*U x) : v = 0 := by
  have he : v*v = 0 := by
    refine lap_positive_zero (hv.2.1.mul hv.2.1) (hv.1.mul hv.1)
      (hv.2.2.1.integrable_mul hv.2.2.1) (fun x => mul_self_nonneg _) ha ?_
    intro x
    rw [lap_mul hv.1 hv.1,Pi.mul_apply]
    have h : lap v x = 2 * U x * v x := by linarith [hv.2.2.2 x]
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_right (hu x) (sq_nonneg (v x)),
      mul_nonneg ha.le (sq_nonneg (v x)),sq_nonneg (dx v x),sq_nonneg (dy v x)]
  exact funext fun x => mul_self_eq_zero.mp (congrFun he x)

namespace Cells.Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma upper_nullity (t : Option ℝ) :
    Count ℝ (fun v => CellKernel t (liftLine c.upper) v ∧ v ≠ 0) 0 := by
  apply count_zero
  rintro v ⟨h,hv⟩
  exact hv (h.eq_zero_of_positive hc.v₀_pos
    (fun x => mul_le_mul_of_nonneg_left (hc.isUpper.minimum x.1) (by norm_num)))

theorem upper_counts :
    (∀ t v, CellForm t v → 0 < cellMass t v →
      c.μ^2 * cellMass t v ≤ cellQ t (liftLine c.upper) v) ∧
    (∀ t, Allowed t (liftLine c.upper) →
      Count ℝ (Negative t (liftLine c.upper)) 0 ∧
      Count ℝ (fun v => CellKernel t (liftLine c.upper) v ∧ v ≠ 0) 0) :=
  ⟨fun _ _ hv _ => hc.upper_gap hv,fun t _ => ⟨hc.upper_index t,hc.upper_nullity t⟩⟩

end Cells.Lines
end Tangential

