module
public import Proofs.Certificate.Trig
public import Proofs.Certificate.Circuit

/-! Polynomial parameter dependence. The integer convolution and the
Cauchy product refer to exactly the same coefficients. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Finset

def cut (f : ℕ → ℝ) (n : ℕ) := ∀ i, n ≤ i → f i = 0
def poly (n : ℕ) (f : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range n, t^i * f i
def con (f g : ℕ → ℝ) (p : ℕ) := ∑ j ∈ range (p+1), f j * g (p-j)

variable {a b c s m n i j : ℕ} {f g : ℕ → ℝ} {t : ℝ}

lemma cut.con (hf : cut f i) (hg : cut g j) (h : i+j ≤ n+1) : cut (con f g) n := by
  intro p hp
  apply sum_eq_zero
  intro k _
  by_cases hk : i ≤ k
  · rw [hf _ hk,zero_mul]
  rw [hg _ (by omega),mul_zero]

lemma poly_eq (hf : cut f n) (t : ℝ) : poly n f t = ∑' i, t^i*f i := by
  exact (tsum_eq_sum fun i hi => by rw [hf _ (not_lt.mp (mt mem_range.mpr hi)),mul_zero]).symm

lemma poly_more (hf : cut f i) (hi : i ≤ n) : poly n f t = poly i f t :=
  (poly_eq (fun _ h => hf _ (hi.trans h) : cut f n) _).trans (poly_eq hf _).symm

lemma poly_mul (hf : cut f i) (hg : cut g j) (h : i+j ≤ n+1) :
    poly n (con f g) t = poly i f t * poly j g t := by
  have hs {r : ℕ} {w : ℕ → ℝ} (hw : cut w r) : Summable fun k => ‖t^k*w k‖ := by
    apply summable_of_ne_finset_zero (s:=range r)
    intro k hk
    rw [hw _ (not_lt.mp (mt mem_range.mpr hk)),mul_zero,norm_zero]
  rw [poly_eq (hf.con hg h),poly_eq hf,poly_eq hg,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hs hf) (hs hg)]
  apply tsum_congr
  intro p
  rw [con,mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have he : t^p = t^k * t^(p-k) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [he]
  ring

lemma poly_add (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    poly n (fun i => f i+g i) t = poly n f t + poly n g t := by
  simp only [poly,mul_add,sum_add_distrib]

lemma poly_const (n : ℕ) (f : ℕ → ℝ) (a t : ℝ) :
    poly n (fun i => a*f i) t = a*poly n f t := by
  simp only [poly,mul_left_comm _ a,mul_sum]

lemma poly_sq (ht : |t| ≤ 1) (n : ℕ) (f : ℕ → ℝ) :
    poly n f t ^ 2 ≤ n * ∑ i ∈ range n, (f i)^2 := by
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs,abs_pow]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
    _ = n := by simp

namespace Enc
variable {u v : ℕ → Tape} {F G : ℕ → Field} {p : ℕ}

lemma zero : Enc b s n m .zero 0 := by
  refine ⟨[],?_,?_,?_,?_,?_⟩
  · simp [Fits]
  · intro _ _; rfl
  · rfl
  · exact le_rfl
  intro _; rfl

lemma total (h : ∀ i, Enc b s n m (u i) (F i)) (p : ℕ) :
    Enc b s n m (Tape.total u p) (∑ i ∈ range p, F i) := by
  induction p with
  | zero => rw [range_zero,sum_empty,Tape.total]; exact zero
  | succ i ih => rw [sum_range_succ,Tape.total]; exact ih.add (h i)

lemma conv (h : ∀ i, Enc b s n m (u i) (F i)) (k : ∀ i, Enc b s a c (v i) (G i)) (p : ℕ) :
    Enc b s (n+a) (m+c) (Tape.conv u v p)
      (fun x => con (fun i => F i x) (fun i => G i x) p) := by
  convert total (fun i => (h i).mul (k (p-i))) (p+1) using 1
  · rfl
  ext x
  simp [con]

lemma mix (r : ℕ → ℤ) (h : ∀ i, Enc b s n m (u i) (F i)) (p : ℕ) :
    Enc b s n m (Tape.mix r u p)
      (fun x => con (fun i => (r i:ℝ)) (fun i => F i x) p) := by
  convert total (fun i => (h (p-i)).times (r i)) (p+1) using 1
  · rfl
  ext x
  simp [con]

end Enc
end Tangential.Certificate
