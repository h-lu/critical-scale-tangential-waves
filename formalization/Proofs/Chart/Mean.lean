module
public import Proofs.Chart.Legal
public import Proofs.Traces.Constant

/-! The central signed digit of a square gives the exact mean. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin Real Tangential.Small

lemma Enc.square_digit {b s n m : ℕ} {u : Tape} {f : Field} (h : Enc b s n m u f)
    (hs : m+m < s) (hb : 2*(u.budget:ℤ)^2 < digits b 1) :
    avg (fun p => f p ^ 2) = digit b (n+n) (u.code*u.code) := by
  obtain ⟨x,hx,_,he,hw,hf⟩ := h.mul h
  have h₀ : (weight x:ℤ) ≤ (u.budget:ℤ)^2 := by
    rw [sq]; exact_mod_cast (show weight x ≤ u.budget*u.budget from hw)
  have hd := hx.digit (b:=b) (i:=0) (j:=0) (by simp) (by simp; omega)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₀ (by norm_num)) hb)
  have hp : waveSum 0 x = fun p => f p ^ 2 := by ext p; simp [waveSum,hf,sq]
  rw [← hp,avg_coeff]
  rw [add_zero,mul_zero,add_zero,Int.toNat_natCast] at hd
  simpa only [he,Tape.mul] using congrArg (Int.cast (R:=ℝ)) hd.symm

namespace Chart
lemma tau_bounds : 113 ≤ 18*tau ∧ 18*tau ≤ 114 := by
  unfold tau
  constructor <;> linarith only [pi_lo,pi_hi]

namespace Data
variable {v : Data} {s : Bool} {i : ℕ} {x : Space}

def term (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (i : ℕ) : Field :=
  (D:ℝ)⁻¹ • grid.row (v.u s) f i

lemma term_est (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (i : ℕ) (p : Pt) :
    |v.term s f i p| ≤ v.costU s f i := by
  simp only [term,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,abs_div,costU,budget,
    Int.ofNat_eq_natCast,Int.cast_natCast,D_cast,abs_of_pos (by norm_num : (0:ℝ)<10^18)]
  exact div_le_div_of_nonneg_right (eval_bound 51 (v.tab s i) f p) (by positivity)

private lemma row_bound (m w j k : ℕ) (hj : j ≤ 12) :
    rowWeight (angle j) k m w ≤ m*(144*2^67) := by
  induction m generalizing k w with
  | zero => simp [rowWeight]
  | succ m ih =>
    have ha : (entry w).natAbs ≤ 2^67 := by
      simp only [entry,Int.ofNat_eq_natCast]
      have := Nat.mod_lt w (by decide : 0 < 2^68)
      omega
    rw [rowWeight,Int.natAbs_mul,angle,Int.ofNat_eq_natCast,Int.natAbs_natCast,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _ _) (Nat.mul_le_mul (Nat.mul_le_mul hj hj) ha)

private lemma table_bound (m : ℕ) (l : Table) (j : ℕ) (hj : j+l.length ≤ 13) :
    tableWeight m angle j l ≤ l.length*(4*(m*(144*2^67))) := by
  induction l generalizing j with
  | nil => simp [tableWeight]
  | cons w l ih =>
    rw [List.length_cons] at hj
    rw [tableWeight,List.length_cons,Nat.succ_mul l.length,add_comm]
    exact Nat.add_le_add (ih (j+1) (by omega))
      (Nat.mul_le_mul_left _ (row_bound m w j 0 (by omega)))

lemma Checked.safe (h : v.Checked s) (i : ℕ) :
    2*((v.ang s i).budget:ℤ)^2 < digits Grid.bits 1 := by
  have hl : (v.tab s i).length ≤ 13 := h.shape.2 _
  have hh : (v.ang s i).budget ≤ 13*(4*(51*(144*2^67))) :=
    (table_bound 51 (v.tab s i) 0 (by omega)).trans (Nat.mul_le_mul_right _ hl)
  have ha : ((v.ang s i).budget:ℤ) ≤ 13*(4*(51*(144*2^67))) := by exact_mod_cast hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
    (by norm_num : (0:ℤ) ≤ 2)) (by decide +kernel)

lemma Checked.read (h : v.Checked s) (i : ℕ) :
    avg (fun p => grid.row (v.u s) angle i p ^ 2) = v.angSq s i := by
  unfold angSq ang
  exact (h.shape.tab angle i).square_digit (by decide) (h.safe i)

lemma Checked.ang_eq (h : v.Checked s)
    (hx : Rep x (physical 1 (v.term s angle i))) :
    ‖x‖^2 = 18*tau*((v.angSq s i:ℝ) / (D:ℝ)^2) := by
  have he := h.shape.tab angle i
  have hc : Continuous (v.term s angle i) := he.continuous.const_smul _
  have hv : Tangential.Data.Even (v.term s angle i) :=
    fun a z => congrArg ((D:ℝ)⁻¹ * ·) (chunk_even 51 0 (v.tab s i) angle a z)
  rw [hx.norm,norm_sq hc hv zero_lt_one (one_mul _) hx.mem]
  have hp : (fun p => v.term s angle i p ^ 2) =
      fun p => ((D:ℝ)⁻¹)^2 * (grid.row (v.u s) angle i p)^2 := by
    ext p; simp [term,mul_pow]
  rw [hp,avg_const,h.read i,inv_pow,inv_mul_eq_div]

lemma Checked.angular_upper (h : v.Checked s) (hi : i < 7)
    (hx : Rep x (physical 1 (v.term s angle i))) : ‖x‖ ≤ v.costK s i := by
  have hh := h.angular _ hi
  simp only [kcheck,Bool.and_eq_true,decide_eq_true_eq,Int.ofNat_eq_natCast] at hh
  have ha := hh.2
  rify at ha
  apply le_of_sq_le_sq _ (v.costK_pos ..)
  rw [h.ang_eq hx,D_cast]
  rw [D_cast] at ha
  by_cases hn : 0 ≤ (v.angSq s i:ℝ)
  · refine (mul_le_mul_of_nonneg_right tau_bounds.2 (by positivity)).trans ?_
    unfold costK
    linarith only [ha]
  have hp := tau_pos
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (by positivity))).trans (sq_nonneg _)

lemma Checked.angular_lower (h : v.Checked true) (hf : v.kfloor = true)
    (hx : Rep x (physical 1 (v.term true angle 0))) : 353/100 ≤ ‖x‖ := by
  simp only [kfloor,decide_eq_true_eq] at hf
  rify at hf
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h.ang_eq hx,D_cast]
  rw [D_cast] at hf
  have hp : 0 ≤ (v.angSq true 0:ℝ) := by linarith only [hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right tau_bounds.1 (by positivity))
  linarith only [hf]

end Data
end Chart
end Tangential.Certificate
