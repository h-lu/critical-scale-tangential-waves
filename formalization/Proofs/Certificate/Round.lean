module
public import Proofs.Certificate.Moment
public import Proofs.Certificate.Numbers

/-! Uniform error in the moment calculation, including the frequency
zero and signed integer division cases. -/
public noncomputable section
namespace Tangential.Certificate
open Real Set

lemma M_pos : 0 < (M:ℝ) := by norm_num [M]
lemma P_pos : 0 < (P:ℝ) := by norm_num [P]
lemma piSq_lower : 9*(P:ℝ) ≤ piSq := by norm_num [P,piSq]
lemma piSq_pos : 0 < (piSq:ℝ) := by norm_num [piSq]
lemma piSq_approx : |(piSq:ℝ)-P*π^2| ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left pi_square P_pos.le
  rw [abs_sub_comm,show (piSq:ℝ) = P*9.869604401089358618834490999876151 by
    norm_num [P,piSq],← mul_sub,abs_mul,abs_of_pos P_pos]
  exact h.trans (by norm_num [P])

lemma rounded (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |(a:ℝ)-d*↑(a/d)| ≤ (d:ℝ) := by
  rw [← Int.cast_mul,← Int.cast_sub,← Int.cast_abs,Int.cast_le (R:=ℝ)]
  have he := Int.emod_add_mul_ediv a d
  rw [show a-d*(a/d) = a%d by omega,abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
  exact (Int.emod_lt_of_pos _ hd).le

lemma moment_abs (r i : ℕ) : |moment r i| ≤ 1 := by
  unfold moment
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans (by norm_num)
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hx.1]
  exact (mul_le_of_le_one_right (pow_nonneg hx.1.le _) (abs_cos_le_one _)).trans
    (pow_le_one₀ hx.1.le hx.2)

lemma round_step {i a b x y s e : ℝ} (hi : 1 ≤ i) (hx : |x| ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 56) (he : 1 ≤ e)
    (hy : |(M:ℝ)*y-s| ≤ e)
    {t w : ℝ} (hw : i^2*π^2*x = a*(w-b*y))
    (ht : |(P:ℝ)*a*(M*w-b*s) - piSq*i^2*t| ≤ piSq*i^2) :
    |(M:ℝ)*x-t| ≤ 10*e := by
  have hp := piSq_pos
  have hP := P_pos
  have hm := M_pos
  have hi' : 1 ≤ i^2 := one_le_pow₀ hi
  have hd : 0 < piSq*i^2 := mul_pos hp (by linarith)
  have h1 : |((piSq:ℝ)-P*π^2)*i^2*M*x| ≤ piSq*i^2*e := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg i),abs_of_pos hm]
    apply (mul_le_of_le_one_right (by positivity) hx).trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right piSq_approx (sq_nonneg i)) hm.le).trans
    refine le_trans ?_ (le_mul_of_one_le_right hd.le he)
    rw [one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num [M,piSq]) (sq_nonneg _)
  have h2 : |(P:ℝ)*(a*b)*(M*y-s)| ≤ 7*(piSq*i^2)*e := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (P:ℝ)*(a*b))]
    apply (mul_le_mul_of_nonneg_left hy (by positivity)).trans
    have h3 := piSq_lower.trans (le_mul_of_one_le_right hp.le hi')
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hab hP.le,h3,hP]) (by linarith)
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd]
  have h3 := mul_le_mul_of_nonneg_left he hd.le
  rw [abs_le] at h1 h2 ht ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,ht.1,ht.2,hd,h3,
    congrArg ((P:ℝ)*M * ·) hw]

end Tangential.Certificate
