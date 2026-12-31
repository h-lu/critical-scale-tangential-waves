module
public import Proofs.Pulse.Translation

/-! Cutoff testing and Fatou on either of the R2 regions. No global
regularity is assumed of the derivatives in the operator kernel. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
variable {t : Option ℝ} {f g : Field} {a : ℝ}

lemma integrable_of_test_limit (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hl : Tendsto (fun n => ∫ x in region t, f x * tensor (cutoff n) (cutoffZ t n) x)
      atTop (𝓝 a)) : IntegrableOn f (region t) := by
  let μ : Measure Pt := volume.restrict (region t)
  let F : ℕ → Field := fun n x => f x * tensor (cutoff n) (cutoffZ t n) x
  have hi (n : ℕ) : Integrable (F n) μ :=
    tensor_int hf (cutoff_compact n) (cutoffZ_test t n)
  have he (x : Pt) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [F,tensor,mul_one] using
      ((cutoff_lim.2.2 x.1).mul ((cutoffZ_lim t).2.2 x.2)).const_mul (f x)
  have ht : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ∂μ) atTop (𝓝 (ENNReal.ofReal a)) := by
    apply (ENNReal.tendsto_ofReal hl).congr'
    refine Eventually.of_forall fun n => ?_
    change ENNReal.ofReal (∫ x, F n x ∂μ) = ∫⁻ x, ‖F n x‖ₑ ∂μ
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    refine congrArg ENNReal.ofReal (integral_congr_ae (Eventually.of_forall fun x => ?_))
    exact (Real.norm_of_nonneg (mul_nonneg (hp x)
      (mul_nonneg (cutoff_nonneg n x.1) (cutoffZ_nonneg t n x.2)))).symm
  refine ⟨hf.aestronglyMeasurable,?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤
  have h := lintegral_liminf_le' (μ := μ) (u := atTop) (fun n => (hi n).aemeasurable.eNorm)
  rw [ht.liminf_eq] at h
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h) ENNReal.ofReal_lt_top
  exact lintegral_congr fun x => (he x).eNorm.liminf_eq.symm

lemma lap_integrable (hf : ContDiff ℝ 2 f) (ha : Allowed t f) (hi : IntegrableOn f (region t))
    (hg : Continuous g) (hj : IntegrableOn g (region t)) (he : ∀ x, 0 ≤ lap f x + g x) :
    IntegrableOn (lap f + g) (region t) := by
  have ht := ((tensor_limit hi cutoff_second_lim (cutoffZ_lim t)).add
    (tensor_limit hi cutoff_lim (cutoffZ_second_lim t))).add (tensor_limit hj cutoff_lim (cutoffZ_lim t))
  apply integrable_of_test_limit ((cont_lap hf).add hg) he
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Pi.add_apply,add_mul]
  rw [← lap_test hf ha (cutoff_compact n) (cutoffZ_test t n),
    integral_add (tensor_int (cont_lap hf) (cutoff_compact n) (cutoffZ_test t n))
      (tensor_int hg (cutoff_compact n) (cutoffZ_test t n))]

end Tangential

