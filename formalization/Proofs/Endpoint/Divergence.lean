module
public import Proofs.Endpoint.Profile

/-! A one-sided neighborhood forces divergence even for a flat minimum. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {J : Line} {G : ℝ → Line} {m z A I L : ℝ}
namespace Profile
variable (h : Profile J G m z A)
include h

lemma local_average :
    Tendsto (fun I => ∫ t in (0:ℝ)..1, scaled m z G I t) (𝓝[<] m)
      (𝓝 (∫ t in (0:ℝ)..1, A * (1 + coeff J z * t^2)⁻¹)) := by
  obtain ⟨r,hr,hh⟩ := h.bound
  have hs : Tendsto (fun I => √(m-I)) (𝓝[<] m) (𝓝 0) := by
    simpa using ((distance_limit m).mono_right nhdsWithin_le_nhds).sqrt
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (A+1)*81) ?_ ?_
    (integrable_const _) (Eventually.of_forall h.scaled_limit)
  · filter_upwards [h.reg] with I hi
    have hi' := hi.1
    have hc : Continuous (scaled m z G I) := continuous_const.mul
      (continuous_const.mul (hi'.comp (continuous_const.add (continuous_const.mul continuous_id))))
    exact hc.aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin,hh,hs.eventually (gt_mem_nhds hr)] with I hi hb hi'
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hm : |along m z I t - z| < r := by
    rw [along,add_sub_cancel_left,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) ht.1.le)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) ht.2).trans_lt hi'
  rw [Real.norm_eq_abs]
  refine (hb _ hm).trans (mul_le_of_le_one_right
    (mul_nonneg (add_nonneg h.pos.le zero_le_one) (by norm_num)) ?_)
  refine rpow_le_one_of_one_le_of_nonpos ((one_le_div (sub_pos.mpr hi)).mpr ?_) (by norm_num)
  exact sub_le_sub_right (h.least _) _

lemma positive : 0 < ∫ t in (0:ℝ)..1, A * (1 + coeff J z * t^2)⁻¹ := by
  have hp := h.pos
  have hn := h.nonneg
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (continuous_const.mul ((continuous_const.add
      (continuous_const.mul (continuous_id.pow 2))).inv₀ (fun t => by
        change (1:ℝ)+coeff J z*t^2 ≠ 0
        positivity))).continuousOn
  · intro y _; positivity
  exact ⟨0,by norm_num,by simp [hp]⟩

omit h in
lemma lower_integral (hg : Continuous (G I)) (hn : ∀ y, 0 ≤ G I y)
    (hp : Function.Periodic (G I) L) (hl : √(m-I) ≤ L) :
    (∫ t in (0:ℝ)..1, scaled m z G I t) / weight (m-I) ≤
    ∫ y in (0:ℝ)..L, G I y := by
  have hw : 0 ≤ weight (m-I) := mul_nonneg (sqrt_nonneg _) (sq_nonneg _)
  rw [show (∫ t in (0:ℝ)..1, scaled m z G I t) = weight (m-I) *
      ∫ y in z..(z+√(m-I)), G I y by
    simp only [scaled,along,intervalIntegral.integral_const_mul]
    rw [mul_left_comm,← smul_eq_mul (√(m-I)),intervalIntegral.smul_integral_comp_add_mul]
    simp]
  have hh : (∫ y in z..(z+√(m-I)), G I y) ≤ ∫ y in (0:ℝ)..L, G I y := by
    have he := hp.intervalIntegral_add_eq z 0
    rw [zero_add] at he
    rw [← he]
    exact intervalIntegral.integral_mono_interval le_rfl
      (le_add_of_nonneg_right (sqrt_nonneg _)) (add_le_add le_rfl hl)
      (Eventually.of_forall hn) (hg.intervalIntegrable _ _)
  rcases hw.eq_or_lt with hz|hk
  · rw [← hz,zero_mul,zero_div]
    exact intervalIntegral.integral_nonneg ((sqrt_nonneg _).trans hl) (fun _ _ => hn _)
  rw [mul_div_cancel_left₀ _ hk.ne']
  exact hh

theorem divergent (hl : 0 < L) (hp : ∀ I, Function.Periodic (G I) L) :
    Tendsto (fun I => ∫ y in (0:ℝ)..L, G I y) (𝓝[<] m) atTop := by
  have hw := (weight_limit.comp (distance_limit m)).inv_tendsto_nhdsGT_zero
  have hh := h.local_average.pos_mul_atTop h.positive hw
  have hs : Tendsto (fun I => √(m-I)) (𝓝[<] m) (𝓝 0) := by
    simpa using ((distance_limit m).mono_right nhdsWithin_le_nhds).sqrt
  apply tendsto_atTop_mono' _ _ hh
  filter_upwards [h.reg,hs.eventually (gt_mem_nhds hl)] with I hg hi'
  exact (div_eq_mul_inv ..).symm.le.trans (lower_integral hg.1 hg.2 (hp I) hi'.le)

end Profile
end Tangential.PulseEnd
