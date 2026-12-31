module
public import Proofs.Chart.Mean

/-! Estimates on the common parameter interval, for scalar or
Hilbert-space polynomials. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Real Finset Set

def seg := Icc (0:ℝ) (1/5)
def r (t : ℝ) := 10*t-1
lemma start : 0 ∈ seg := ⟨le_rfl,by norm_num⟩
variable {t u : ℝ}
lemma range_r (ht : t ∈ seg) : |r t| ≤ 1 := by
  rw [r,abs_le]
  constructor <;> linarith only [ht.1,ht.2]

lemma pow_est (ht : t ∈ seg) (i : ℕ) : |r t ^ i| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (range_r ht)

lemma pow_lip (ht : t ∈ seg) (hu : u ∈ seg) (i : ℕ) :
    |r t^i - r u^i| ≤ 10*i*|t-u| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,show r t^i*r t-r u^i*r u =
      (r t^i-r u^i)*r t+r u^i*(10*(t-u)) by unfold r; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10),Nat.cast_succ]
    exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (range_r ht) |>.trans ih)
      (mul_le_of_le_one_left (by positivity) (pow_est hu i))).trans_eq (by ring)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {a : ℕ → E} {b : ℕ → ℝ}
def series (n : ℕ) (a : ℕ → E) (t : ℝ) := ∑ i ∈ range n, r t^i • a i

lemma series_le (ht : t ∈ seg) (h : ∀ i < n, ‖a i‖ ≤ b i) :
    ‖series n a t‖ ≤ ∑ i ∈ range n, b i := by
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_est ht i)).trans (h i (mem_range.mp hi))

lemma series_tail (ht : t ∈ seg) (h : ∀ i < n+1, ‖a i‖ ≤ b i) :
    ‖series (n+1) a t - a 0‖ ≤ ∑ i ∈ range n, b (i+1) := by
  rw [series,sum_range_succ',pow_zero,one_smul,add_sub_cancel_right]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_est ht _)).trans
    (h _ (Nat.succ_lt_succ (mem_range.mp hi)))

lemma series_move (ht : t ∈ seg) (hu : u ∈ seg) (h : ∀ i < n+1, ‖a i‖ ≤ b i) :
    ‖series (n+1) a t - series (n+1) a u‖ ≤ 2*∑ i ∈ range n, b (i+1) := by
  rw [two_mul,← sub_sub_sub_cancel_right _ _ (a 0)]
  exact (norm_sub_le ..).trans (add_le_add (series_tail ht h) (series_tail hu h))

lemma series_lip (ht : t ∈ seg) (hu : u ∈ seg) (h : ∀ i < n, ‖a i‖ ≤ b i) :
    ‖series n a t - series n a u‖ ≤ (∑ i ∈ range n, 10*(i:ℝ)*b i)*|t-u| := by
  rw [series,series,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_right_comm (10*_)]
  exact mul_le_mul (pow_lip ht hu _) (h i (mem_range.mp hi)) (norm_nonneg _) (by positivity)

namespace Data
variable {v : Data} {s : Bool}

def W (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (t : ℝ) := predict 51 7 (v.u s) f (r t)
def w (v : Data) (s : Bool) (t : ℝ) := physical 1 (v.W s unit t)

lemma W_series (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (t : ℝ) (p : Pt) :
    v.W s f t p = series 7 (fun i => v.term s f i p) t := by
  simp only [W,predict,poly,series,term,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,
    ← mul_div_assoc,← sum_div]
  rfl

lemma term_norm (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (p : Pt) (i : ℕ) (_ : i < 7) :
    ‖v.term s f i p‖ ≤ v.costU s f i := by rw [Real.norm_eq_abs]; exact v.term_est ..

lemma W_bound (h : v.Checked s) (ht : t ∈ seg) (p : Pt) :
    |v.W s unit t p| ≤ boxSize s := by
  rw [W_series,← Real.norm_eq_abs]
  exact (series_le ht (v.term_norm s unit p)).trans h.limits.all

lemma W_move (h : v.Checked s) (ht : t ∈ seg) (p : Pt) :
    |v.W s unit t p - v.W s unit 0 p| ≤ nearSize s := by
  rw [W_series,W_series,← Real.norm_eq_abs]
  exact (series_move (n:=6) ht start (v.term_norm s unit p)).trans h.limits.move

lemma W_lip (h : v.Checked s) (ht : t ∈ seg) (hu : u ∈ seg) (p : Pt) :
    |v.W s unit t p - v.W s unit u p| ≤ |t-u| := by
  rw [W_series,W_series,← Real.norm_eq_abs]
  exact (series_lip ht hu (v.term_norm s unit p)).trans
    (mul_le_of_le_one_left (abs_nonneg _) h.limits.speed)

lemma W_normal (h : v.Checked s) (ht : t ∈ seg) (p : Pt) :
    |v.W s normal t p| ≤ 1000 := by
  rw [W_series,← Real.norm_eq_abs]
  exact (series_le ht (v.term_norm s normal p)).trans h.limits.normals

lemma W_normal_lip (h : v.Checked s) (ht : t ∈ seg) (hu : u ∈ seg) (p : Pt) :
    |v.W s normal t p - v.W s normal u p| ≤ 1000*|t-u| := by
  rw [W_series,W_series,← Real.norm_eq_abs]
  exact (series_lip ht hu (v.term_norm s normal p)).trans
    (mul_le_mul_of_nonneg_right h.limits.dxSpeed (abs_nonneg _))

end Data
end Tangential.Certificate.Chart
