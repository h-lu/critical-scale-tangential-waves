module
public import Proofs.Certificate.Words
public import Mathlib

/-! A signed digit may be recovered by rounding to the nearest
integer before reduction. The error budget is the total absolute
coefficient mass, so negative coefficients cause no borrow problem. -/
@[expose] public section
namespace Tangential.Certificate
variable {b k i : ℕ} {c v w x y z : ℤ}

lemma digits_pow (b k : ℕ) : digits b k = (2:ℤ)^(b*k) := by simp [digits]
lemma digits_pos (b k : ℕ) : 0 < digits b k := by rw [digits_pow]; positivity
lemma digits_add (b k i : ℕ) : digits b (k+i) = digits b k * digits b i := by
  simp only [digits_pow,Nat.mul_add,pow_add]
lemma digits_mono (b : ℕ) {i j : ℕ} (h : i ≤ j) : digits b i ≤ digits b j := by
  rw [digits_pow,digits_pow]
  exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ h)

def Carries (b k : ℕ) (v c w : ℤ) : Prop :=
  |c| ≤ w ∧ ∃ q : ℤ,
    digits b 1 * |v - digits b k * (c + q * digits b 1)| ≤ digits b k * w

namespace Carries

lemma zero (b k : ℕ) : Carries b k 0 0 0 := ⟨by simp,0,by simp⟩

lemma add (h : Carries b k v c w) (g : Carries b k x y z) :
    Carries b k (v+x) (c+y) (w+z) := by
  obtain ⟨hc,p,hp⟩ := h
  obtain ⟨hy,q,hq⟩ := g
  refine ⟨(abs_add_le ..).trans (add_le_add hc hy),p+q,?_⟩
  rw [show v+x-digits b k*(c+y+(p+q)*digits b 1) =
      (v-digits b k*(c+p*digits b 1))+(x-digits b k*(y+q*digits b 1)) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (digits_pos b 1).le).trans
  rw [mul_add,mul_add _ w z]
  exact add_le_add hp hq

lemma term (v : ℤ) (b i k : ℕ) :
    Carries b k (v * digits b i) (if i = k then v else 0) |v| := by
  rcases lt_trichotomy i k with hi|rfl|hi
  · rw [ite_eq_right hi.ne]
    refine ⟨by simp,0,?_⟩
    simp only [zero_mul,add_zero,mul_zero,sub_zero,abs_mul,abs_of_pos (digits_pos b i)]
    have hh := digits_mono b (show 1+i ≤ k by omega)
    rw [digits_add] at hh
    exact (show digits b 1 * (|v| * digits b i) = digits b 1 * digits b i * |v| by ring).le.trans
      (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  · rw [ite_eq_left rfl]
    refine ⟨le_rfl,0,?_⟩
    rw [zero_mul,add_zero,mul_comm v,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (digits_pos ..).le (abs_nonneg _)
  rw [ite_eq_right hi.ne']
  refine ⟨by simp,v * digits b (i-(k+1)),?_⟩
  have he : digits b i = digits b k * digits b 1 * digits b (i-(k+1)) := by
    rw [← digits_add,← digits_add,show k+1+(i-(k+1))=i by omega]
  rw [he,show v*(digits b k*digits b 1*digits b (i-(k+1))) -
      digits b k*(0+v*digits b (i-(k+1))*digits b 1) = 0 by ring,abs_zero,mul_zero]
  exact mul_nonneg (digits_pos ..).le (abs_nonneg _)

lemma read (h : Carries b k v c w) (hw : 2*w < digits b 1) : digit b k v = c := by
  obtain ⟨hc,q,hq⟩ := h
  let M := c+q*digits b 1
  have hD := digits_pos b k
  have hB := digits_pos b 1
  have herr : 2*|v-digits b k*M| < digits b k := by
    apply lt_of_mul_lt_mul_left _ hB.le
    change digits b 1 * |v-digits b k*M| ≤ _ at hq
    linarith only [hq,mul_lt_mul_of_pos_left hw hD]
  have hq' : (2*v+digits b k)/(2*digits b k) = M := by
    rw [Int.ediv_eq_iff_of_pos (by positivity)]
    have he := abs_le.mp (le_rfl : |v-digits b k*M| ≤ |v-digits b k*M|)
    constructor <;> linarith only [he.1,he.2,herr]
  unfold digit
  dsimp only
  rw [hq']
  unfold M
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  rw [add_right_comm,Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

end Carries
end Tangential.Certificate
