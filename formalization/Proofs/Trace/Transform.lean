module
public import Proofs.Trace.Log

/-! Weak supersolution inequality on the portion where the test function is
supported. An L² majorant handles the zero set in the limit ε → 0. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Ground

def error (u w : Field) (r : ℝ) : Field := fun x => w x ^ 2 * (r/(r+|u x|))

variable {t : Option ℝ} {u U : Field} {v : Jet} {a B r : ℝ}

lemma error_bound (hr : 0 < r) (u w : Field) (x : Pt) :
    ‖error u w r x‖ ≤ w x ^ 2 := by
  have h : r/(r+|u x|) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (abs_nonneg _))
  rw [error,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) h

lemma error_meas (hv : CellForm t v) (h : Continuous u) (r : ℝ) :
    AEStronglyMeasurable (error u v.1 r) (volume.restrict (region t)) :=
  hv.int_mass.aestronglyMeasurable.mul
    (measurable_const.div (measurable_const.add h.abs.measurable)).aestronglyMeasurable

lemma error_int (hv : CellForm t v) (h : Continuous u) (hr : 0 < r) :
    IntegrableOn (error u v.1 r) (region t) :=
  hv.int_mass.mono' (error_meas hv h r) (Eventually.of_forall (error_bound hr _ _))

lemma vanish_error (hv : CellForm t v) (h : Continuous u)
    (hs : ∀ᵐ x ∂volume.restrict (region t), v.1 x = 0 ∨ 0 < u x) :
    Tendsto (fun n => ∫ x in region t, error u v.1 (rate n) x) atTop (𝓝 0) := by
  have hl (x : Pt) (hx : v.1 x = 0 ∨ 0 < u x) :
      Tendsto (fun n => error u v.1 (rate n) x) atTop (𝓝 0) := by
    rcases hx with hx|hx
    · simp [error,hx]
    have h1 : (0:ℝ) + |u x| ≠ 0 := by positivity
    simpa [error] using (rate_lim.div (rate_lim.add_const |u x|) h1).const_mul (v.1 x ^ 2)
  simpa using tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (region t)) (F := fun n => error u v.1 (rate n))
    (f := fun _ => 0) (fun x => v.1 x^2) (fun _ => error_meas hv h _)
    hv.int_mass (fun n => Eventually.of_forall (error_bound (rate_pos n) _ _))
    (hs.mono hl)

lemma ratio {x : Pt} (hr : 0 < r) (hx : 0 < u x) (hB : -B ≤ 2*U x)
    (hp : a*u x ≤ -lap u x+2*U x*u x) :
    a - (a+B)*(r/(r+|u x|)) ≤ 2*U x - lap u x/(r+u x) := by
  rw [abs_of_pos hx,← mul_div_assoc,← sub_nonneg]
  have hpos : 0 < r+u x := by positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_left hB hr.le]

theorem inequality (hv : CellForm t v) (hu : Matched U) (h : Regular t u)
    (hs : ∀ᵐ x ∂volume.restrict (region t), v.1 x = 0 ∨ 0 < u x)
    (hB : ∀ x, -B ≤ 2*U x)
    (hp : ∀ x, 0 < u x → a*u x ≤ -lap u x+2*U x*u x) :
    a * cellMass t v ≤ cellQ t U v := by
  have h0 := tendsto_const_nhds (x := a*cellMass t v) (f := atTop (α := ℕ))
  have ht := h0.sub ((vanish_error hv h.reg.continuous hs).const_mul (a+B))
  rw [mul_zero,sub_zero] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let r := rate n
  have hr : 0 < r := rate_pos n
  have h1 : IntegrableOn (fun x => a*v.1 x^2) (region t) := hv.int_mass.const_mul _
  have h2 : IntegrableOn (fun x => (a+B)*error u v.1 r x) (region t) :=
    (error_int hv h.reg.continuous hr).const_mul _
  change a*cellMass t v - (a+B)*(∫ x in region t, error u v.1 r x) ≤ _
  rw [cellMass,sqMass,← integral_const_mul,← integral_const_mul,← integral_sub h1 h2]
  refine hv.ground hu (test_x h hr) (test_y h hr) (h1.sub h2) ?_
  filter_upwards [hs] with x hx
  rcases hx with hx|hx
  · simp [error,hx]
  rw [correction_eq h hr hx.le,error]
  linarith only [mul_le_mul_of_nonneg_right (ratio hr hx (hB x) (hp x hx)) (sq_nonneg (v.1 x))]

end Ground
end Tangential

