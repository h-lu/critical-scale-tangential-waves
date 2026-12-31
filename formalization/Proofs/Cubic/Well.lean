module
public import Proofs.Cubic.Speed
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! Pointwise comparison with the explicit hyperbolic potential.
The square root of the rescaled height satisfies a scalar inequality. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Set
variable {c : Cells}

def height (c : Cells) (s : ℝ) := Real.sqrt ((c.lower s+2*c.depth)/(3*c.depth))
def th (c : Cells) (s : ℝ) := Real.tanh (c.rateB*s)
def well (c : Cells) (s : ℝ) := 3*c.depth*c.th s^2-2*c.depth

namespace Lines
variable (hc : c.Lines)
include hc

omit hc in
lemma th_der (c : Cells) (s : ℝ) : HasDerivAt c.th (c.rateB*(1-c.th s^2)) s := by
  have h := (Real.hasDerivAt_tanh _).comp s ((hasDerivAt_id' s).const_mul c.rateB)
  simpa only [th,Function.comp_def,Real.one_sub_tanh_sq,mul_one,mul_comm _ c.rateB] using! h

lemma height_eq {s : ℝ} (hs : 0 ≤ s) :
    3*c.depth*c.height s^2 = c.lower s + 2*c.depth := by
  have hb := hc.depth_pos
  have h : 0 ≤ c.lower s + 2*c.depth := by
    have hu := hc.lower_incr.monotoneOn self_mem_Ici hs hs
    unfold depth; linarith
  rw [height,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity : 3*c.depth ≠ 0)]

lemma height_der {s : ℝ} (hs : 0 < s) :
    0 < c.height s ∧ HasDerivAt c.height (deriv c.lower s/(6*c.depth*c.height s)) s := by
  have hb := hc.depth_pos
  have h : 0 < c.lower s + 2*c.depth := by
    have hu := hc.lower_incr self_mem_Ici hs.le hs
    unfold depth; linarith
  have hh : 0 < (c.lower s+2*c.depth)/(3*c.depth) := by positivity
  have hr := Real.sqrt_pos.mpr hh
  refine ⟨hr,?_⟩
  convert (((hc.lower_du s).add_const (2*c.depth)).div_const (3*c.depth)).sqrt hh.ne' using 1
  · rfl
  unfold height
  field_simp; ring

lemma height_speed {s : ℝ} (hs : 0 < s) (hu : c.lower s ≤ c.depth) :
    c.rateB * (1-c.height s^2) ≤ deriv c.lower s/(6*c.depth*c.height s) := by
  have hb := hc.depth_pos
  have hh := (hc.height_der hs).1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (hc.lower_up _ hs).le
  have he := hc.height_eq hs.le
  have ht : c.lower s = 3*c.depth*c.height s^2-2*c.depth := by linarith only [he]
  have hv := hc.speed_nonneg hs.le hu
  rw [speed,ht] at hv
  rw [mul_pow,mul_pow,hc.rateB_sq]
  linarith only [hv]

lemma height_ge {s : ℝ} (hs : 0 ≤ s) : c.th s ≤ c.height s := by
  have hb := hc.depth_pos
  obtain ⟨R,hR,hR'⟩ := hc.lower_large s
  have he : 1 < c.height R := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 3*c.depth)).mpr
      (show 1 * (3*c.depth) < c.lower R+2*c.depth by linarith)
    simpa only [height,Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hh
  have h0 : c.th 0 - c.height 0 = 0 := by
    have h := hc.height_eq (s:=0) le_rfl
    have hz : c.height 0^2 = 0 := by
      apply mul_left_cancel₀ (by positivity : 3*c.depth ≠ 0)
      rw [h,depth,mul_zero]; ring
    simp [th,sq_eq_zero_iff.mp hz]
  have hd : Continuous (c.th-c.height) := by
    have hu := hc.2.1.1.continuous
    exact (show Continuous c.th from continuous_iff_continuousAt.2 fun x =>
        (th_der c x).continuousAt).sub (((hu.add continuous_const).div_const _).sqrt)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hs.trans hR.le))
    hd.continuousOn
  by_contra! hn
  have ht' : c.height t < c.th t := sub_pos.mp <|
    (sub_pos.mpr hn).trans_le (hmax (show s ∈ Icc 0 R from ⟨hs,hR.le⟩))
  have h1 : c.th t < 1 := Real.tanh_lt_one _
  have h2 : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [h0,ht'])
  have h3 : t < R := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [ht',he,h1])
  have hm := hmax.isLocalMax (Icc_mem_nhds h2 h3)
  obtain ⟨hp,hd'⟩ := hc.height_der h2
  have hx := hm.hasDerivAt_eq_zero ((th_der c t).sub hd')
  have hl : c.lower t ≤ c.depth := by
    have h := pow_le_pow_left₀ hp.le (ht'.trans h1).le 2
    nlinarith only [hc.height_eq h2.le,mul_le_mul_of_nonneg_left h hb.le]
  have hu := hc.height_speed h2 hl
  have hy := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht' hp.le (by decide : 2 ≠ 0)) hc.rateB_pos
  linarith only [hx,hu,hy]

theorem lower_well {s : ℝ} (hs : 0 ≤ s) : c.well s ≤ c.lower s := by
  have hn : 0 ≤ c.th s := Real.tanh_nonneg (mul_nonneg hc.rateB_pos.le hs)
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hc.height_ge hs) 2) hc.depth_pos.le
  unfold well
  linarith only [h,hc.height_eq hs]

end Lines
end Tangential.Cells

