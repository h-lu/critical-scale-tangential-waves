module
public import Proofs.Traces.Constant

/-! Coefficient sums control the polynomial and its drift from the
central trial on the full parameter interval. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real Finset
variable {t : ℝ} {u : Tables} {m n : ℕ}

def raw (m : ℕ) (u : Tables) (a : ℕ → ℕ → ℤ) (t : ℝ) : Field :=
  fun x => poly u.length (fun i => eval m (u[i]?.getD []) a x) t

lemma raw_nil (m : ℕ) (a : ℕ → ℕ → ℤ) (t : ℝ) : raw m [] a t = 0 := by
  ext x
  simp [raw,poly]

lemma raw_cons (m : ℕ) (l : Table) (u : Tables) (a : ℕ → ℕ → ℤ) (t : ℝ) :
    raw m (l::u) a t = eval m l a + (fun x => t * raw m u a t x) := by
  ext x
  simp only [raw,poly,List.length_cons,sum_range_succ',Pi.add_apply,List.getElem?_cons_zero,
    Option.getD_some,List.getElem?_cons_succ,pow_zero,one_mul,pow_succ',mul_sum,mul_assoc]
  rw [add_comm]

lemma raw_cont (m : ℕ) (u : Tables) (a : ℕ → ℕ → ℤ) (t : ℝ) : Continuous (raw m u a t) := by
  exact cont_poly _ (fun i : ℕ => eval m (u[i]?.getD []) a)
    (fun i => (eval_enc 1 1 _ (u[i]?.getD []).length _ a (Nat.le_succ _)).continuous) t

lemma raw_bound (m : ℕ) (u : Tables) (a : ℕ → ℕ → ℤ) (ht : |t| ≤ 1) (x : Pt) :
    |raw m u a t x| ≤ weightSum m a u := by
  induction u with
  | nil => simp [raw_nil,weightSum]
  | cons l u ih =>
    rw [raw_cons,Pi.add_apply,weightSum,Nat.cast_add]
    refine (abs_add_le ..).trans (add_le_add (eval_bound ..) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

lemma raw_mean_bound (m : ℕ) (u : Tables) (ht : |t| ≤ 1) :
    |avg (raw (m+1) u unit t)| ≤ meanSum u := by
  induction u with
  | nil => simp [raw_nil,meanSum,avg]
  | cons l u ih =>
    rw [raw_cons,avg_add (f:=eval (m+1) l unit) (chunk_modes _ 0 l).smooth.continuous
      (g:=fun x => t*raw (m+1) u unit t x) (continuous_const.mul (raw_cont ..)),
      avg_const,meanSum,Int.cast_add,Int.natCast_natAbs,Int.cast_abs]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · exact (congrArg abs (eval_mean m l)).le
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

lemma predict_bound (m : ℕ) (hu : u.length = n) (a : ℕ → ℕ → ℤ) (ht : |t| ≤ 1) (x : Pt) :
    |predict m n u a t x| ≤ size m a u := by
  subst n
  change |raw m u a t x / D| ≤ _
  rw [abs_div,abs_of_pos (show (0:ℝ) < D by rw [D_cast]; positivity)]
  exact div_le_div_of_nonneg_right (raw_bound _ _ _ ht x) (by rw [D_cast]; positivity)

lemma predict_mean (m : ℕ) (hu : u.length = n) (ht : |t| ≤ 1) :
    meanFloor u ≤ avg (predict (m+1) n u unit t) := by
  subst n
  rw [show predict (m+1) u.length u unit t =
      fun x => (D:ℝ)⁻¹ * raw (m+1) u unit t x from funext fun x => div_eq_inv_mul ..,
    avg_const,← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (by rw [D_cast]; positivity)
  cases u with
  | nil => simp [raw_nil,avg,meanTerm,meanSum]
  | cons l u =>
    rw [raw_cons,avg_add (f:=eval (m+1) l unit) (chunk_modes _ 0 l).smooth.continuous
      (g:=fun x => t*raw (m+1) u unit t x) (continuous_const.mul (raw_cont ..)),avg_const,eval_mean]
    have h := raw_mean_bound m u ht
    have hh := (neg_abs_le (t*avg (raw (m+1) u unit t)))
    rw [abs_mul] at hh
    simp only [List.headD_cons,List.tail_cons]
    linarith only [hh,(mul_le_of_le_one_left (abs_nonneg _) ht).trans h]

lemma drift (m : ℕ) (hu : u.length = n) (a : ℕ → ℕ → ℤ) (ht : |t| ≤ 1) (x : Pt) :
    |predict m n u a t x - predict m n u a 0 x| ≤ size m a u.tail := by
  subst n
  change |raw m u a t x / D - raw m u a 0 x / D| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < D by rw [D_cast]; positivity)]
  refine div_le_div_of_nonneg_right ?_ (by rw [D_cast]; positivity)
  cases u with
  | nil => simp [raw_nil,weightSum]
  | cons l u =>
    simp only [raw_cons,Pi.add_apply,zero_mul,add_zero,add_sub_cancel_left,List.tail_cons,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (raw_bound _ _ _ ht _)

end Tangential.Certificate
