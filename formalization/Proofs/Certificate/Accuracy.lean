module
public import Proofs.Certificate.Round
public import Proofs.Certificate.Cosine

/-! A uniform absolute error for the rounded integer moments. -/
public noncomputable section
namespace Tangential.Certificate
variable {r i m : ℕ}

lemma accuracy_zero (r : ℕ) : |(M:ℝ)*moment r 0 - rawMoment r 0| ≤ 1 := by
  rw [moment_zero,rawMoment]
  have h := rounded M (show (0:ℤ) < 2 * Int.ofNat r + 1 by rw [Int.ofNat_eq_natCast]; positivity)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.ofNat_eq_natCast,Int.cast_natCast,
    Int.cast_one] at h
  rw [Int.ofNat_eq_natCast]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*r+1 by positivity)
  conv_lhs => lhs; rw [← abs_of_pos (by positivity : (0:ℝ) < 2*r+1)]
  rw [← abs_mul,mul_sub,mul_left_comm _ (M:ℝ),mul_one_div_cancel (by positivity),mul_one,mul_one]
  exact h

lemma accuracy (hr : r ≤ 4) (i : ℕ) :
    |(M:ℝ)*moment r i - rawMoment r i| ≤ (10:ℝ)^r := by
  cases i with
  | zero => exact (accuracy_zero _).trans (one_le_pow₀ (by norm_num))
  | succ i =>
    induction r with
    | zero => simp [rawMoment,moment_one (Nat.succ_pos i)]
    | succ r ih =>
      have hk : 0 < piSq * (Int.ofNat (i+1))^2 := by
        rw [Int.ofNat_eq_natCast]
        unfold piSq
        positivity
      have h1 : (1:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
      have h2 : (r:ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
      rw [show (10:ℝ)^(r+1)=10*10^r by ring]
      apply round_step h1 (moment_abs _ _) (by positivity : (0:ℝ) ≤ 2*r+2)
        (by positivity : (0:ℝ) ≤ 2*r+1) (by nlinarith)
        (one_le_pow₀ (by norm_num)) (ih (by omega)) (moment_step r (i+1))
      rw [rawMoment]
      convert rounded (P * (2 * Int.ofNat r + 2) *
        (M*(-1:ℤ)^(i+1)-(2*Int.ofNat r+1)*rawMoment r (i+1))) hk using 1 <;>
        simp only [Int.ofNat_eq_natCast] <;> push_cast <;> rfl

lemma moment_error (hr : r ≤ 4) (i : ℕ) :
    |(M:ℝ)*moment r i - rawMoment r i| ≤ 10000 :=
  (accuracy hr i).trans ((pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) hr).trans_eq (by norm_num))

lemma moments_fits (s n : ℕ) (hm : m ≤ n) (r : ℕ) :
    Fits s n n (moments r m) := by
  induction m with
  | zero => simp [moments,Fits]
  | succ m ih =>
    rw [moments,fits_cons,fits_cons]
    simp only [Int.ofNat_eq_natCast,abs_neg,abs_of_nonneg (Int.natCast_nonneg _),mul_zero,
      add_zero]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,ih (by omega)⟩

lemma moments_coeff (r m : ℕ) (i j : ℤ) :
    coeff i j (moments r m) =
      if j = 0 ∧ i.natAbs ≤ m then rawMoment r i.natAbs else 0 := by
  induction m with
  | zero =>
    simp only [moments,coeff,Bool.and_eq_true,beq_iff_eq,add_zero]
    split_ifs <;> first | rfl | omega | congr 1; omega
  | succ m ih =>
    rw [moments,coeff,coeff,ih]
    simp only [Bool.and_eq_true,beq_iff_eq,Int.ofNat_eq_natCast]
    split_ifs <;> (try simp only [add_zero,zero_add]) <;>
      first | omega | congr 1; omega

end Tangential.Certificate
