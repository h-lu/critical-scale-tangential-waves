module
public import Proofs.Endpoint.Profile

/-! The full contribution of one nondegenerate minimum. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {J : Line} {G : ℝ → Line} {m z A I t r a : ℝ}

def major (A a t : ℝ) := (A+1)*81 * (1 + (√(a/2)*t)^2) ^ (-(3:ℝ)/4)
def window (m z r : ℝ) (G : ℝ → Line) (I : ℝ) : Line :=
  ((along m z I) ⁻¹' Metric.ball z r).indicator (scaled m z G I)

lemma major_int (ha : 0 < a) (A : ℝ) : Integrable (major A a) := by
  have hb : 0 < √(a/2) := sqrt_pos.mpr (half_pos ha)
  have hu : Integrable (fun x : ℝ => (1 + ‖x‖^2)^(-(3/2:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  have hh := (hu.comp_mul_left' hb.ne').const_mul ((A+1)*81)
  simpa only [Real.norm_eq_abs,sq_abs,show -(3/2:ℝ)/2 = -(3:ℝ)/4 by norm_num] using! hh

lemma scaled_integral (G : ℝ → Line) (hi : I < m) (r z : ℝ) :
    (∫ t, window m z r G I t) = weight (m-I) * ∫ y in Metric.ball z r, G I y := by
  let H := (Metric.ball z r).indicator (G I)
  have he (t : ℝ) : window m z r G I t = √(m-I) * (weight (m-I) * H (along m z I t)) := by
    unfold H
    by_cases ht : along m z I t ∈ Metric.ball z r
    · rw [window,indicator_of_mem (mem_preimage.mpr ht),scaled,indicator_of_mem ht]
    rw [window,indicator_of_notMem (mt mem_preimage.mp ht),indicator_of_notMem ht,mul_zero,mul_zero]
  have ht := Measure.integral_comp_mul_left (fun x => H (z+x)) (√(m-I))
  have hp := sqrt_pos.mpr (sub_pos.mpr hi)
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr hp),smul_eq_mul] at ht
  simp only [he,integral_const_mul,along]
  rw [ht,mul_left_comm,mul_inv_cancel_left₀ hp.ne']
  unfold H
  rw [integral_indicator measurableSet_ball]

lemma window_meas (hg : Continuous (G I)) (m z r : ℝ) :
    AEStronglyMeasurable (window m z r G I) volume := by
  have ha : Continuous (along m z I) := continuous_const.add (continuous_const.mul continuous_id)
  have hh : Continuous (scaled m z G I) :=
    continuous_const.mul (continuous_const.mul (hg.comp ha))
  exact hh.aestronglyMeasurable.indicator (ha.measurable measurableSet_ball)

namespace Profile
variable (h : Profile J G m z A)
include h

lemma dominated (hp : 0 < coeff J z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ I in 𝓝[<] m, ∀ t,
      ‖window m z r G I t‖ ≤ major A (coeff J z) t := by
  obtain ⟨b,hb,hh⟩ := h.bound
  obtain ⟨a,ha,he⟩ := Metric.mem_nhds_iff.mp (h.lower hp)
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with r hr
  filter_upwards [self_mem_nhdsWithin,hh] with I hi hu
  intro t
  rw [window]
  have hA := h.pos
  by_cases ht : along m z I t ∈ Metric.ball z r
  · rw [indicator_of_mem (mem_preimage.mpr ht),Real.norm_eq_abs]
    have hl := he (Metric.ball_subset_ball (lt_min_iff.mp hr.2).1.le ht)
    rw [Metric.mem_ball,Real.dist_eq] at ht
    refine (hu _ (ht.trans (lt_min_iff.mp hr.2).2)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)) (by positivity))
    rw [le_div_iff₀ (sub_pos.mpr (show I < m from hi)),mul_pow,sq_sqrt (half_pos hp).le]
    have hd := sub_pos.mpr (show I < m from hi)
    change coeff J z / 2 * (along m z I t - z)^2 ≤ J (along m z I t)-m at hl
    rw [show (along m z I t - z)^2 = (m-I)*t^2 by rw [along,add_sub_cancel_left,mul_pow,
      sq_sqrt hd.le]] at hl
    linarith only [hl]
  rw [indicator_of_notMem (mt mem_preimage.mp ht),norm_zero]
  unfold major; positivity

lemma contribution (hp : 0 < coeff J z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Tendsto
      (fun I => weight (m-I) * ∫ y in Metric.ball z r, G I y) (𝓝[<] m)
      (𝓝 (A * (π / √(coeff J z)))) := by
  filter_upwards [self_mem_nhdsWithin,h.dominated hp] with r hr hm
  have hf : (∫ t : ℝ, A * (1+coeff J z*t^2)⁻¹) = A * (π / √(coeff J z)) := by
    have he := integral_univ_inv_one_add_mul_sq (√(coeff J z))
    simp only [mul_pow,sq_sqrt hp.le,abs_of_pos (sqrt_pos.mpr hp)] at he
    rw [integral_const_mul,he]
  rw [← hf]
  have ht : ∀ᶠ I in 𝓝[<] m, (∫ t, window m z r G I t) =
      weight (m-I) * ∫ y in Metric.ball z r, G I y := by
    filter_upwards [self_mem_nhdsWithin] with I hi
    exact scaled_integral G hi r z
  refine Tendsto.congr' ht (tendsto_integral_filter_of_dominated_convergence _
    (h.reg.mono fun I hi => window_meas hi.1 _ _ _)
    (hm.mono fun I hi => Eventually.of_forall hi) (major_int hp A) ?_)
  filter_upwards with t
  apply (h.scaled_limit t).congr'
  filter_upwards [(along_limit m z t).eventually (Metric.ball_mem_nhds z hr)] with I hi
  exact (indicator_of_mem (mem_preimage.mpr hi) _).symm

end Profile
end Tangential.PulseEnd
