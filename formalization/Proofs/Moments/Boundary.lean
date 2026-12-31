module
public import Proofs.Moments.Laplace

/-! Monotone convergence at σ = 0. The finite higher moments here
follow from the smooth axis convention and are not inputs to the
representation theorem. -/
public noncomputable section
namespace Tangential.Moments
open Set Filter MeasureTheory
open scoped Topology NNReal ContDiff
variable {f : Line} {μ : Measure ℝ≥0}

lemma kernel_mono (n : ℕ) (p : ℝ≥0) : Monotone (fun i => kernel n (rate i) p) := by
  intro i j hij
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ?_ p.coe_nonneg))) (pow_nonneg p.coe_nonneg _)
  simpa only [one_div,rate] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < i+1)
    (add_le_add_left (Nat.cast_le.mpr hij) (1:ℝ))

lemma kernel_cont (n : ℕ) (t : ℝ) : Continuous (kernel n t) := by
  unfold kernel
  fun_prop

lemma kernel_lim (n : ℕ) (p : ℝ≥0) :
    Tendsto (fun i => kernel n (rate i) p) atTop (𝓝 (kernel n 0 p)) := by
  have h : Continuous (fun t => kernel n t p) := by unfold kernel; fun_prop
  exact (h.tendsto _).comp rate_lim

lemma closed_moment (h : EvenSmooth f) (hm : TauCeti.RepresentsLaplace μ (inTime f))
    (n : ℕ) : Integrable (kernel n 0) μ ∧
      inTime (Gamma^[n] f) 0 = ∫ p, kernel n 0 p ∂μ := by
  let := hm.isFiniteMeasure
  have hi (i) := kernel_int μ n (rate_pos i)
  have ht : Tendsto (fun i => ∫ p, kernel n (rate i) p ∂μ) atTop (𝓝 (inTime (Gamma^[n] f) 0)) :=
    (((cont (h.iter n)).tendsto _).comp rate_lim).congr'
      (Eventually.of_forall fun i => positive_moment h hm n (rate_pos i))
  have hk : Integrable (kernel n 0) μ := by
    have hl := lintegral_tendsto_of_tendsto_of_monotone
      (μ := μ) (f := fun i p => ENNReal.ofReal (kernel n (rate i) p))
      (F := fun p => ENNReal.ofReal (kernel n 0 p))
      (fun i => (kernel_cont n (rate i)).measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun p i j hij => ENNReal.ofReal_le_ofReal (kernel_mono n p hij))
      (Eventually.of_forall fun p => ENNReal.tendsto_ofReal (kernel_lim n p))
    have he : ENNReal.ofReal (inTime (Gamma^[n] f) 0) = ∫⁻ p, ENNReal.ofReal (kernel n 0 p) ∂μ := by
      apply tendsto_nhds_unique _ hl
      exact (ENNReal.tendsto_ofReal ht).congr' (Eventually.of_forall fun i =>
        ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (kernel_nonneg n _)))
    refine ⟨(kernel_cont _ _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (kernel_nonneg n _)),← he]
    exact ENNReal.ofReal_lt_top
  exact ⟨hk,tendsto_nhds_unique ht (integral_tendsto_of_tendsto_of_monotone hi hk
    (Eventually.of_forall (kernel_mono n)) (Eventually.of_forall (kernel_lim n)))⟩

lemma moment (h : EvenSmooth f) (hm : TauCeti.RepresentsLaplace μ (inTime f))
    (n : ℕ) (s : ℝ) : Integrable (kernel n (s^2/2)) μ ∧
      Gamma^[n] f s = ∫ p, kernel n (s^2/2) p ∂μ := by
  let := hm.isFiniteMeasure
  rw [← eval (h.iter n) s]
  rcases (show 0 ≤ s^2/2 by positivity).eq_or_lt with he|ht
  · rw [← he]; exact closed_moment h hm n
  exact ⟨kernel_int _ _ ht,positive_moment h hm n ht⟩

end Tangential.Moments

