module
public import Proofs.LiftGap.Primitive

/-! Optimizing the square over derivatives, allowing the signed length to vanish at turning sections. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {g q r : Line} {A B : ℝ}

def errorSq (g q r : Line) : Line := fun z => (g z * q z - r z)^2

lemma error_int (hg : compactLine g) (hq : Continuous q) (hr : compactLine r) :
    Integrable (errorSq g q r) :=
  line_sq_int (hg.1.continuous.mul hq |>.sub hr.1.continuous) (hg.2.mul_right.sub hr.2)

lemma approx (hq : Continuous q) (hB : ∀ t, |q t| ≤ B) (hr : compactLine r)
    (h : ∀ p, compactLine p → A ≤ ∫ z, errorSq (deriv p) q r z) (hg : compactLine g) :
    A ≤ 2 * ∫ z, errorSq g q r z := by
  obtain ⟨p,hp,hd,C,hC,hb⟩ := primitive hg
  have ht : Tendsto (fun n => 2*(C*B)^2 * (∫ s, deriv (cutoff n) s ^ 2) +
      2 * ∫ z, errorSq g q r z) atTop (𝓝 (2 * ∫ z, errorSq g q r z)) := by
    simpa using (cutoff_cost_zero.const_mul (2*(C*B)^2)).add_const (2 * ∫ z, errorSq g q r z)
  refine ge_of_tendsto ht ?_
  filter_upwards [cutoff_same hg.2] with n hn
  have hc := cutoff_compact n
  have ha : compactLine (cutoff n * p) := ⟨hc.1.mul hp,hc.2.mul_right⟩
  refine (h _ ha).trans ?_
  have h1 := (line_sq_int hc.der.1.continuous hc.der.2).const_mul (2*(C*B)^2)
  have h2 := (error_int hg hq hr).const_mul 2
  rw [← integral_const_mul,← integral_const_mul (2:ℝ),← integral_add h1 h2]
  refine integral_mono (error_int ha.der hq hr) (h1.add h2) fun z => ?_
  have hh : (p z*q z)^2 ≤ (C*B)^2 := by
    rw [← sq_abs (p z*q z),abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hb _) (hB _) (abs_nonneg _) hC.le) _
  change errorSq _ _ _ z ≤ 2*(C*B)^2 * deriv (cutoff n) z^2 + 2*errorSq g q r z
  rw [errorSq,deriv_mul (hc.1.differentiable (by simp) z) (hp.differentiable (by simp) z),
    hd,hn,errorSq]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (deriv (cutoff n) z)),
    sq_nonneg (deriv (cutoff n) z * (p z*q z) - (g z*q z - r z))]

def regularized (q r : Line) (n : ℕ) : Line := fun z => r z * (q z / (q z^2 + rate n))

lemma regularized_compact (hq : ContDiff ℝ ∞ q) (hr : compactLine r) (n : ℕ) :
    compactLine (regularized q r n) :=
  ⟨hr.1.mul (hq.div ((hq.pow 2).add contDiff_const) (fun _ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (rate_pos n)).ne')),
    hr.2.mul_right (f':=fun z => q z / (q z^2 + rate n))⟩

lemma error_eq (q r : Line) (n : ℕ) (z : ℝ) :
    errorSq (regularized q r n) q r z = (r z * (rate n / (q z^2 + rate n)))^2 := by
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg (q z)) (rate_pos n)
  rw [errorSq,regularized]
  field_simp
  ring

theorem optimize (hq : ContDiff ℝ ∞ q) (hB : ∀ t, |q t| ≤ B) (hr : compactLine r)
    (hz : ∀ z, q z = 0 → r z = 0)
    (h : ∀ p, compactLine p → A ≤ ∫ z, errorSq (deriv p) q r z) : A ≤ 0 := by
  have hg := regularized_compact hq hr
  have ht : Tendsto (fun n => ∫ z, errorSq (regularized q r n) q r z) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ:=volume)]
    refine tendsto_integral_of_dominated_convergence (fun z => r z ^ 2)
      (fun n => (error_int (hg n) hq.continuous hr).aestronglyMeasurable)
      (line_sq_int hr.1.continuous hr.2) ?_ ?_
    · intro n
      filter_upwards with z
      have hn := rate_pos n
      have hl : rate n / (q z^2 + rate n) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
      rw [error_eq,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) hl)
    filter_upwards with z
    simp_rw [error_eq]
    by_cases he : q z = 0
    · simp [hz z he]
    simpa using! ((rate_lim.div ((tendsto_const_nhds (x:=q z^2)).add rate_lim)
      (by simpa using pow_ne_zero 2 he)).const_mul (r z)).pow 2
  simpa using ge_of_tendsto (ht.const_mul 2)
    (Eventually.of_forall fun n => approx hq.continuous hB hr h (hg n))

end Tangential.LiftGap

