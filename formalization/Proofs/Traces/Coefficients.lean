module
public import Proofs.Certificate.Join
public import Proofs.Traces.Param

/-! Convert the sequential decoder to a double sum, padded out to any
common angular degree. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real Finset
variable {m n : ℕ} {l : Table} {u : Tables}

lemma atWord_succ (w i : ℕ) : atWord w (i+1) = atWord (rest w) i := by
  rw [atWord,atWord,rest,Nat.div_div_eq_div_mul,pow_succ']

lemma line_sum (a : ℕ → ℤ) (i m w : ℕ) (x : ℝ) :
    line a i m w x =
    ∑ k ∈ range m, (a (i+k):ℝ)*atWord w k*cos (((i+k:ℕ):ℝ)*x) := by
  induction m generalizing i w with
  | zero => simp [line]
  | succ m ih =>
    rw [line,ih,sum_range_succ',add_comm]
    congr 1
    · exact sum_congr rfl fun k _ => by rw [atWord_succ,show i+(k+1) = i+1+k by omega]
    simp [atWord]

def basis (x : Pt) (i j : ℕ) := 4 * cos (i*(π*x.1)) * cos (j*x.2)

lemma basis_le (x : Pt) (i j : ℕ) : |basis x i j| ≤ 4 := by
  unfold basis
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    (mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _))

lemma block_sum (m j w : ℕ) (f : ℕ → ℕ → ℤ) (x : Pt) :
    block m j w f x = ∑ i ∈ range m, (f j i:ℝ) * basis x i j * atWord w i := by
  simp only [block,line_sum,zero_add,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by unfold basis; ring

lemma chunk_sum (m j : ℕ) (hl : l.length ≤ n) (f : ℕ → ℕ → ℤ) (x : Pt) :
    chunk m j l f x = ∑ k ∈ range n, ∑ i ∈ range m,
      (f (j+k) i:ℝ) * basis x i (j+k) * atRow l i k := by
  induction n generalizing j l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [chunk,rows,re]
  | succ n ih =>
    cases l with
    | nil => simp [chunk,rows,re,atRow]
    | cons w l =>
      rw [chunk_cons,Pi.add_apply,block_sum,ih _ (by simpa using hl),sum_range_succ',add_comm]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [show j+(k+1) = j+1+k by omega]
        rfl

def synth (m n : ℕ) (f : ℕ → ℕ → ℤ) (g : Coeff) : Field :=
  fun x => ∑ j ∈ range n, ∑ i ∈ range m, (f j i:ℝ)*basis x i j*g i j

lemma eval_eq (m : ℕ) (hl : l.length ≤ n) (f : ℕ → ℕ → ℤ) (x : Pt) :
    eval m l f x = synth m n f (atRow l) x := by
  simpa only [chunk,eval,synth,zero_add] using chunk_sum m 0 hl f x

lemma synth_bound (g : Coeff) (x : Pt) : |synth m n unit g x| ≤ (costAt m n g:ℝ) := by
  simp only [synth,unit,costAt,total_eq,Int.ofNat_eq_natCast]
  push_cast
  simp only [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [one_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (basis_le ..) (abs_nonneg _)

lemma predict_eq (m : ℕ) (hl : ∀ i : ℕ, (u[i]?.getD []).length ≤ n)
    (f : ℕ → ℕ → ℤ) (t : ℤ) (x : Pt) :
    predict m u.length u f t x = synth m n f (endpoint u t) x / D := by
  unfold predict poly
  simp_rw [eval_eq m (hl _),synth,endpoint,combine,total_eq]
  push_cast
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring

end Tangential.Certificate
