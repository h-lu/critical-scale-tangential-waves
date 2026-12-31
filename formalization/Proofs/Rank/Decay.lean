module
public import Proofs.Rank.Machine
public import Waves.Normal

/-! Outward-rounded exponentials. -/
@[expose] public noncomputable section
namespace Tangential.Rank

def fp (a : ℕ) := (a : ℝ)/D

lemma D_pos : 0 < (D : ℝ) := by norm_num [D]
lemma fp_nonneg (a : ℕ) : 0 ≤ fp a := by unfold fp; positivity

lemma floor_le (a b : ℕ) : ((a/b:ℕ):ℝ)*b ≤ a := by
  rw [mul_comm]
  exact_mod_cast Nat.mul_div_le a b

lemma ceil_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ ((a/b+1:ℕ):ℝ)*b := by
  push_cast
  rw [add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) hb).le

lemma dn_le (a b : ℕ) : fp (dn a b) ≤ fp a * fp b := by
  unfold fp dn
  have hh := floor_le (a*b) D
  rw [Nat.cast_mul] at hh
  have hd := D_pos
  field_simp
  linarith

lemma up_ge (a b : ℕ) : fp a * fp b ≤ fp (up a b) := by
  unfold fp up
  have hh := ceil_ge (a*b) D (by decide)
  rw [Nat.cast_mul] at hh
  have hd := D_pos
  field_simp
  linarith

lemma square_le (n a : ℕ) : fp (square dn n a) ≤ fp a ^ (2^n) := by
  induction n with
  | zero => simp [square]
  | succ n ih =>
    rw [square,pow_succ,pow_mul,sq]
    exact (dn_le _ _).trans (mul_self_le_mul_self (fp_nonneg _) ih)

lemma square_ge (n a : ℕ) : fp a ^ (2^n) ≤ fp (square up n a) := by
  induction n with
  | zero => simp [square]
  | succ n ih =>
    rw [square,pow_succ,pow_mul,sq]
    exact (mul_self_le_mul_self (pow_nonneg (fp_nonneg _) _) ih).trans (up_ge _ _)

lemma approx_dn (a m : ℕ) (hm : 0 < m) :
    fp (D*(m-a)/m) ≤ Real.exp (-(a:ℝ)/m) := by
  have hp : 0 < (m:ℝ) := by positivity
  by_cases h : a ≤ m
  · refine le_trans ?_ (Real.add_one_le_exp _)
    have hh := floor_le (D*(m-a)) m
    rw [Nat.cast_mul,Nat.cast_sub h] at hh
    unfold fp
    have hd := D_pos
    field_simp
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp [fp,(Real.exp_pos _).le]

lemma approx_up (a m : ℕ) (hm : 0 < m) :
    Real.exp (-(a:ℝ)/m) ≤ fp (D*m/(m+a)+1) := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [neg_div,Real.exp_neg]
  have h1 : 0 < (a:ℝ)/m+1 := by positivity
  refine ((inv_le_inv₀ (Real.exp_pos _) h1).mpr (Real.add_one_le_exp _)).trans ?_
  have hh := ceil_ge (D*m) (m+a) (by omega)
  rw [Nat.cast_mul,Nat.cast_add m a] at hh
  unfold fp
  have hd := D_pos
  field_simp
  linarith

lemma exp_recover (a b n : ℕ) :
    Real.exp (-(a:ℝ)/(↑(b*2^n:ℕ))) ^ (2^n) = Real.exp (-(a:ℝ)/b) := by
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  by_cases hb : b = 0
  · simp [hb]
  have : (b:ℝ) ≠ 0 := by positivity
  field_simp

lemma low_le (a b : ℕ) (hb : 0 < b) : fp (low a b) ≤ Real.exp (-(a:ℝ)/b) := by
  nth_rw 1 [← exp_recover a b rounds]
  exact (square_le _ _).trans (pow_le_pow_left₀ (fp_nonneg _) (approx_dn _ _ (by positivity)) _)

lemma high_ge (a b : ℕ) (hb : 0 < b) : Real.exp (-(a:ℝ)/b) ≤ fp (high a b) := by
  nth_rw 1 [← exp_recover a b rounds]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (approx_up _ _ (by positivity)) _).trans
    (square_ge _ _)

end Tangential.Rank
