module
public import Proofs.Moments.Boundary

/-! Transport to the measure on ℝ specified in Waves.Normal, with
all moments at every section and no mass on the negative half-line. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped NNReal Topology ContDiff

structure GaussianMoments (f : Line) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  support : μ (Iio 0) = 0
  int : ∀ n : ℕ, ∀ s : ℝ, Integrable (fun t => t^n * gaussian t s) μ
  value : ∀ n : ℕ, ∀ s : ℝ, Gamma^[n] f s = ∫ t, t^n * gaussian t s ∂μ

variable {f : Line} {μ : Measure ℝ}

lemma gaussian_pos (t s : ℝ) : 0 < gaussian t s := Real.exp_pos _
lemma gaussian_zero (t : ℝ) : gaussian t 0 = 1 := by simp [gaussian]
lemma gaussian_le_one {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : gaussian t s ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg s)) (by norm_num))

theorem CompletelyMonotone.measure (hc : CompletelyMonotone f) (h : EvenSmooth f) :
    ∃ μ : Measure ℝ, GaussianMoments f μ := by
  obtain ⟨ν,hν⟩ := Moments.represent h hc
  let := hν.isFiniteMeasure
  let j : ℝ≥0 → ℝ := fun x => x
  have hj : Measurable j := NNReal.continuous_coe.measurable
  have hm (n : ℕ) (s : ℝ) : Continuous (fun t : ℝ => t^n * gaussian t s) := by
    unfold gaussian; fun_prop
  have he (n : ℕ) (s : ℝ) :
      (fun p => j p ^ n * gaussian (j p) s) = Moments.kernel n (s^2/2) := by
    funext p
    rw [Moments.kernel,gaussian]
    dsimp [j]
    ring_nf
  refine ⟨ν.map j,inferInstance,?_,?_,?_⟩
  · rw [Measure.map_apply hj measurableSet_Iio]
    have hh : j ⁻¹' Iio 0 = ∅ := eq_empty_of_forall_notMem (fun p hp => p.coe_nonneg.not_gt hp)
    rw [hh,measure_empty]
  · intro n s
    rw [integrable_map_measure (hm n s).aestronglyMeasurable hj.aemeasurable]
    change Integrable (fun p => j p ^ n * gaussian (j p) s) ν
    rw [he]; exact (Moments.moment h hν n s).1
  · intro n s
    rw [integral_map hj.aemeasurable (hm n s).aestronglyMeasurable,he]
    exact (Moments.moment h hν n s).2

namespace GaussianMoments
variable (h : GaussianMoments f μ)
include h
lemma ae : ∀ᵐ t ∂μ, 0 ≤ t := by
  rw [ae_iff]
  simp only [not_le]
  exact h.support

lemma mass (s : ℝ) : f s = ∫ t, gaussian t s ∂μ := by simpa using h.value 0 s
lemma first (s : ℝ) : Gamma f s = ∫ t, t * gaussian t s ∂μ := by simpa using h.value 1 s
lemma integrable (s : ℝ) : Integrable (fun t => gaussian t s) μ := by simpa using h.int 0 s
lemma int_first (s : ℝ) : Integrable (fun t => t * gaussian t s) μ := by simpa using h.int 1 s
lemma moment_zero (n : ℕ) : Gamma^[n] f 0 = ∫ t, t^n ∂μ := by
  simpa only [gaussian_zero,mul_one] using h.value n 0
lemma int_zero (n : ℕ) : Integrable (fun t => t^n) μ := by
  simpa only [gaussian_zero,mul_one] using h.int n 0
lemma integrable_id : Integrable (fun t => t) μ := by simpa using h.int_zero 1

end GaussianMoments
end Tangential

