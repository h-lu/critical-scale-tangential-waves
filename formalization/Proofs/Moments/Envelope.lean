module
public import Proofs.Moments.Comparison

/-! Pointwise potential estimates required for the Gaussian tests. -/
@[expose] public noncomputable section
namespace Tangential
open Set Moments
open scoped ContDiff
variable {f : Line}

lemma compare_quadratic_lower {a b : ℝ} (h : EvenSmooth f)
    (h0 : a ≤ f 0) (h1 : ∀ t, 0 < t → b ≤ -Gamma f t) (s : ℝ) : a + b*s^2/2 ≤ f s := by
  have ht (t : ℝ) (ht : 0 < t) : -Gamma (-f) t ≤ -b := by
    have he : Gamma (-f) = -Gamma f := by
      have hh := radial_neg (show Axial (liftLine f) from h)
      exact funext fun s => congrFun hh (s,0)
    rw [he,Pi.neg_apply]
    exact neg_le_neg (h1 t ht)
  have hh := compare_quadratic h.neg (neg_le_neg h0) ht s
  rw [Pi.neg_apply] at hh
  linarith only [hh]

namespace Cells
def slopeV (c : Cells) := -Gamma c.V

namespace Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma slopeV_even : EvenSmooth c.slopeV := hc.V_even.gamma.neg
lemma slopeV_zero : c.slopeV 0 = 1/2 := by
  change -m c.V 1 = _
  rw [hc.V_m₁]; ring

lemma slopeV_pos (s : ℝ) : 0 < c.slopeV s := by
  rcases eq_or_ne s 0 with rfl|hs
  · rw [hc.slopeV_zero]; norm_num
  rw [← hc.slopeV_even.abs s,slopeV,Pi.neg_apply,Gamma,ite_eq_right (abs_pos.mpr hs).ne',
    V_scale,deriv_scaleLine,scaleLine]
  have hp := hc.isUpper.increasing _ (mul_pos hc.unitScale_pos (abs_pos.mpr hs))
  have hv := hc.v₀_pos
  have hr := hc.unitScale_pos
  rw [neg_div,neg_neg]
  positivity

lemma slopeV_upper (s : ℝ) : c.slopeV s ≤ 1/2 :=
  (hc.potential_complete.bound hc.slopeV_even s).trans_eq hc.slopeV_zero

lemma slopeV_lower (s : ℝ) : (1-s^2/10)/2 ≤ c.slopeV s := by
  have h1 (t : ℝ) (_ : 0 < t) : -1/10 ≤ -Gamma c.slopeV t := by
    have h2 : Gamma c.slopeV t ≤ m c.slopeV 1 :=
      hc.potential_complete.next.bound hc.slopeV_even.gamma _
    rw [slopeV,hc.U_m] at h2
    change Gamma (-Gamma c.V) t ≤ -m c.V 2 at h2
    exact (show -(1:ℝ)/10 = -(1/10) by ring).le.trans (neg_le_neg
      (h2.trans hc.central_bounds.2.le))
  linarith only [compare_quadratic_lower hc.slopeV_even hc.slopeV_zero.ge h1 s]

lemma V_upper (s : ℝ) : c.V s ≤ 1+s^2/4 := by
  have hh := compare_quadratic hc.V_even hc.V_zero.le
    (b := 1/2) (fun t _ => hc.slopeV_upper t) s
  linarith only [hh]

lemma V_lower (s : ℝ) : 1+s^2/4-s^4/80 ≤ c.V s := by
  have hp (t : ℝ) : HasDerivAt (fun x : ℝ => 1+x^2/4-x^4/80)
      (t*((1-t^2/10)/2)) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).div_const 4).const_add 1).fun_sub
      (((hasDerivAt_id' t).fun_pow 4).div_const 80) using 1
    norm_num; ring
  have he : |s|^4 = s^4 := by rw [show |s|^4 = (|s|^2)^2 by ring,sq_abs]; ring
  rw [← hc.V_even.abs s,← sq_abs s,← he]
  refine compare_on_right hp hc.V_even.derivative (by simp [hc.V_zero]) (abs_nonneg _) ?_
  intro t ht
  have hh := mul_le_mul_of_nonneg_left (hc.slopeV_lower t) ht.1.le
  rw [slopeV,Pi.neg_apply,mul_neg] at hh
  exact hh

lemma V_d2_lower (s : ℝ) : (1-s^2/5)*c.slopeV s ≤ deriv (deriv c.V) s := by
  have h1 : Gamma c.slopeV |s| / c.slopeV |s| ≤ Gamma c.slopeV 0 / c.slopeV 0 :=
    hc.potential_complete.ratio hc.slopeV_even hc.slopeV_pos self_mem_Ici (abs_nonneg s) (abs_nonneg s)
  rw [hc.slopeV_even.gamma.abs,hc.slopeV_even.abs,
    div_le_div_iff₀ (hc.slopeV_pos _) (hc.slopeV_pos _),hc.slopeV_zero] at h1
  have h2 : Gamma c.slopeV 0 < 1/10 := by
    change m (-Gamma c.V) 1 < _
    rw [hc.U_m]; exact hc.central_bounds.2
  have h3 : Gamma c.slopeV s ≤ c.slopeV s / 5 := by
    linarith only [h1,mul_lt_mul_of_pos_right h2 (hc.slopeV_pos s)]
  have h4 : Gamma c.slopeV s = -Gamma (Gamma c.V) s :=
    congrFun (radial_neg (show Axial (liftLine (Gamma c.V)) from hc.V_even.gamma)) (s,0)
  rw [h4] at h3
  rw [hc.V_even.second,show c.slopeV s = -Gamma c.V s from rfl]
  rw [slopeV,Pi.neg_apply] at h3
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg s)]


lemma slopeV_D_lower (s : ℝ) : 1/12-s^2/60 ≤ Gamma c.slopeV s := by
  have he : m c.slopeV 2 ≤ 1/30 := by
    rw [slopeV,hc.U_m]
    change -m c.V 3 ≤ _
    linarith only [hc.V_m₃,hc.central_bounds.1]
  have hd : 1/12 ≤ Gamma c.slopeV 0 := by
    change _ ≤ m (-Gamma c.V) 1
    rw [hc.U_m]
    exact hc.central_bounds.1.le
  have h1 (t : ℝ) (_ : 0 < t) : -(1/30) ≤ -Gamma (Gamma c.slopeV) t :=
    neg_le_neg ((hc.potential_complete.next.next.bound hc.slopeV_even.gamma.gamma t).trans he)
  linarith only [compare_quadratic_lower hc.slopeV_even.gamma hd h1 s]

lemma slopeV_taylor (s : ℝ) : c.slopeV s ≤ 1/2-s^2/24+s^4/240 := by
  have hp (t : ℝ) : HasDerivAt (fun x : ℝ => 1/2-x^2/24+x^4/240)
      (-(t*(1/12-t^2/60))) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).div_const 24).const_sub (1/2)).fun_add
      (((hasDerivAt_id' t).fun_pow 4).div_const 240) using 1
    norm_num; ring
  have he : |s|^4 = s^4 := by rw [show |s|^4 = (|s|^2)^2 by ring,sq_abs]; ring
  rw [← hc.slopeV_even.abs s,← sq_abs s,← he]
  refine compare_on_right hc.slopeV_even.derivative hp (by simp [hc.slopeV_zero]) (abs_nonneg _) ?_
  exact fun t ht => neg_le_neg (mul_le_mul_of_nonneg_left (hc.slopeV_D_lower t) ht.1.le)

lemma V_taylor (s : ℝ) : c.V s ≤ 1+s^2/4-s^4/96+s^6/1440 := by
  have hp (t : ℝ) : HasDerivAt (fun x : ℝ => 1+x^2/4-x^4/96+x^6/1440)
      (t*(1/2-t^2/24+t^4/240)) t := by
    convert (((((hasDerivAt_id' t).fun_pow 2).div_const 4).const_add 1).fun_sub
      (((hasDerivAt_id' t).fun_pow 4).div_const 96)).fun_add
      (((hasDerivAt_id' t).fun_pow 6).div_const 1440) using 1
    norm_num; ring
  have he : |s|^4 = s^4 := by rw [show |s|^4 = (|s|^2)^2 by ring,sq_abs]; ring
  have he' : |s|^6 = s^6 := by rw [show |s|^6 = (|s|^2)^3 by ring,sq_abs]; ring
  rw [← hc.V_even.abs s,← sq_abs s,← he,← he']
  refine compare_on_right hc.V_even.derivative hp (by simp [hc.V_zero]) (abs_nonneg _) ?_
  intro t ht
  have hh := mul_le_mul_of_nonneg_left (hc.slopeV_taylor t) ht.1.le
  rw [slopeV,Pi.neg_apply,mul_neg] at hh
  exact hh

lemma V_box_upper {s : ℝ} (hs : s^2 ≤ 3) : c.V s ≤ 1+s^2/4-s^4/128 := by
  linarith only [hc.V_taylor s,pow_nonneg (sq_nonneg s) 2,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ s^4 by positivity)]

end Lines
end Cells
end Tangential
