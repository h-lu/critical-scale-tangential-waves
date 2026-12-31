module
public import Proofs.Traces.Measure

/-! The mean is exactly the zero Fourier coefficient. Its lower
bound gives a negative direction without an extra norm computation. -/
public noncomputable section
namespace Tangential.Certificate
open Real Finset

lemma avg_mode₀ (a : Atom) :
    avg (mode 0 a) = if a.i = 0 ∧ a.j = 0 then 1 else 0 := by
  rw [mode_avg]
  by_cases hi : a.i = 0
  · simp [hi,moment_zero]
  simp [hi,moment_one (Int.natAbs_pos.mpr hi)]

lemma avg_coeff (s : Series) : avg (waveSum 0 s) = coeff 0 0 s := by
  induction s with
  | nil => simp [waveSum,re,avg,coeff]
  | cons a l ih =>
    rw [wave_cons,avg_add (f:=fun p => a.v*mode 0 a p) (continuous_const.mul (mode_cont ..)) (wave_cont ..),
      avg_const,avg_mode₀,ih,coeff]
    simp only [Bool.and_eq_true,beq_iff_eq,Int.cast_add,Int.cast_ite,Int.cast_zero,mul_ite,
      mul_one,mul_zero]

lemma coeff_lift {j : ℤ} (hj : j ≠ 0) (x : Series) :
    coeff 0 0 (liftRow j x) = 0 := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    unfold liftRow at *
    simp [coeff,hj,ih]

lemma coeff_single (x : ℕ) (m i : ℕ) (hi : 0 < i) :
    coeff 0 0 (liftRow 0 (row (unit 0) i m x)) = 0 := by
  induction m generalizing x i with
  | zero => rfl
  | succ m ih =>
    unfold liftRow at *
    simp [row,coeff,hi.ne',ih _ _ (Nat.succ_pos i)]

lemma coeff_high (m j : ℕ) (l : Table) (hj : 0 < j) : coeff 0 0 (rows m unit j l) = 0 := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    have hh : (j:ℤ) ≠ 0 := by positivity
    rw [rows,coeff_append,coeff_append,coeff_lift hh,Int.ofNat_eq_natCast,
      coeff_lift (neg_ne_zero.mpr hh),ih _ (Nat.succ_pos _)]
    simp

lemma coeff_first (m : ℕ) (l : Table) :
    coeff 0 0 (rows (m+1) unit 0 l) = meanTerm l := by
  cases l with
  | nil => rfl
  | cons w l =>
    rw [rows,coeff_append,coeff_append,coeff_high _ _ _ (by decide)]
    have hh := coeff_single (rest w) m 1 (by decide)
    unfold liftRow at *
    simp [row,coeff,hh,unit,meanTerm]
    ring

lemma eval_mean (m : ℕ) (l : Table) : avg (eval (m+1) l unit) = meanTerm l := by
  rw [← coeff_first m,← avg_coeff]
  unfold waveSum eval
  simp

lemma avg_sq_ge {f : Field} (h : Continuous f) : avg f ^ 2 ≤ avg (fun p => f p^2) := by
  have unit_avg (a : ℝ) : avg (fun _ => a) = a := by
    rw [avg_line (f:=fun _ => a) continuous_const]
    simp
  let a := avg f
  have hc : Continuous (fun x => 2*a*f x) := continuous_const.mul h
  have hq : ∀ x ∈ box, 2*a*f x ≤ f x^2 + a^2 :=
    fun x _ => by linarith only [sq_nonneg (f x-a)]
  have hh := avg_le hc (g:=(fun x => f x^2) + (fun _ => a^2))
    ((h.pow 2).add continuous_const) hq
  rw [avg_add (f:=fun x => f x^2) (h.pow _) continuous_const,unit_avg,avg_const] at hh
  unfold a at hh
  linarith only [hh]

end Tangential.Certificate
