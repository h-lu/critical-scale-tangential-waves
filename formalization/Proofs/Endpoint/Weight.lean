module
public import Proofs.Endpoint.Quadratic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The normalizing factor in the two endpoint limits and a uniform logarithmic bound. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

def lag (d : ℝ) := log (1/d)
def weight (d : ℝ) := √d * lag d ^ 2
def ratio (d x : ℝ) := (lag d / lag x)^2 / (x / d)

variable {m d x : ℝ}

lemma distance_limit (m : ℝ) : Tendsto (fun I => m-I) (𝓝[<] m) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [sub_self,id_eq] using
      (show Tendsto id (𝓝[<] m) (𝓝 m) from nhdsWithin_le_nhds).const_sub m
  filter_upwards [self_mem_nhdsWithin] with I hi
  exact sub_pos.mpr hi

lemma lag_limit : Tendsto lag (𝓝[>] 0) atTop := by
  unfold lag
  simp only [one_div]
  exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

lemma weight_limit : Tendsto weight (𝓝[>] 0) (𝓝[>] 0) := by
  have hg : Tendsto (fun d => √d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sqrt_zero] using (continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact sqrt_pos.mpr hd
  have hs := hg.inv_tendsto_nhdsGT_zero
  have he := ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hs).const_mul 4
  rw [mul_zero] at he
  refine tendsto_nhdsWithin_iff.mpr ⟨he.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with d hd
    change 0 < d at hd
    simp only [Function.comp_apply,Pi.inv_apply,div_inv_eq_mul,one_mul,add_zero,log_inv,log_sqrt hd.le,weight,lag,one_div]
    ring
  filter_upwards [self_mem_nhdsWithin,lag_limit.eventually (eventually_gt_atTop 0)] with d hd hl
  exact mul_pos (sqrt_pos.mpr hd) (pow_pos hl _)

lemma lag_ratio (hd : 0 < d) (hx : 0 < x) (hl : lag x ≠ 0) :
    lag d / lag x = 1 + log (x/d) / lag x := by
  have he : lag d = lag x + log (x/d) := by
    rw [lag,lag,log_div hx.ne' hd.ne',one_div,one_div,log_inv,log_inv]
    ring
  rw [he,add_div,div_self hl]

lemma ratio_bound (hd : 0 < d) (hx : d ≤ x) (hl : 1 ≤ lag x) :
    0 ≤ ratio d x ∧ ratio d x ≤ 81 * (x/d) ^ (-(3:ℝ)/4) := by
  have hp := hd.trans_le hx
  have ht : 1 ≤ x/d := (le_div_iff₀ hd).mpr (by simpa)
  have hn : 0 < x/d := zero_lt_one.trans_le ht
  have hu := Real.log_nonneg ht
  have hm := one_le_rpow ht (show (0:ℝ) ≤ 1/8 by norm_num)
  have hh : 1 + log (x/d) / lag x ≤ 9 * (x/d) ^ (1/8:ℝ) := by
    have hs := div_le_self hu hl
    have hk := log_le_rpow_div hn.le (show (0:ℝ) < 1/8 by norm_num)
    linarith only [hs,hk,hm]
  have hv := pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hu (zero_le_one.trans hl))) hh 2
  rw [ratio,lag_ratio hd hp (zero_lt_one.trans_le hl).ne']
  refine ⟨div_nonneg (sq_nonneg _) hn.le,(div_le_iff₀ hn).mpr (hv.trans ?_)⟩
  rw [mul_pow,← rpow_mul_natCast hn.le,mul_assoc,← rpow_add_one hn.ne']
  norm_num

lemma ratio_limit {α : Type*} {l : Filter α} {d x : α → ℝ} {a : ℝ}
    (hd : Tendsto d l (𝓝[>] 0)) (hx : Tendsto x l (𝓝[>] 0))
    (ha : 0 < a) (hh : Tendsto (fun i => x i / d i) l (𝓝 a)) :
    Tendsto (fun i => ratio (d i) (x i)) l (𝓝 a⁻¹) := by
  have hl := lag_limit.comp hx
  have hn := (hh.log ha.ne').div_atTop hl
  have ht : Tendsto (fun i => lag (d i) / lag (x i)) l (𝓝 1) := by
    have hh' := hn.const_add 1
    rw [add_zero] at hh'
    apply hh'.congr'
    filter_upwards [hd.eventually self_mem_nhdsWithin,hx.eventually self_mem_nhdsWithin,
      hl.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃
    exact (lag_ratio h₁ h₂ h₃.ne').symm
  simpa only [one_pow,one_div] using! (ht.pow 2).div hh ha.ne'

end Tangential.PulseEnd
