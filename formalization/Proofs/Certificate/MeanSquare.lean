module
public import Proofs.Certificate.Residual

/-! Uniform mean-square control by the seven integer bounds. -/
public noncomputable section
namespace Tangential.Certificate
open MeasureTheory Finset Set

lemma avg_le {f g : Field} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ box, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right
    (setIntegral_mono_on (box_int hf) (box_int hg) (measurableSet_Ioo.prod measurableSet_Ioo) h)
    (by unfold tau; positivity)

lemma avg_sum (n : ℕ) (F : ℕ → Field) (h : ∀ i, Continuous (F i)) :
    avg (fun x => ∑ i ∈ range n, F i x) = ∑ i ∈ range n, avg (F i) := by
  unfold avg
  rw [integral_finsetSum (f:=F) _ (fun i _ => box_int (h i)),sum_div]

lemma cont_poly (n : ℕ) (F : ℕ → Field) (hf : ∀ i, Continuous (F i)) (t : ℝ) :
    Continuous (fun x => poly n (fun i => F i x) t) :=
  continuous_finsetSum (range n) (f:=fun i x => t^i * F i x)
    (fun i _ => continuous_const.mul (hf i))

lemma avg_poly_sq (n : ℕ) (F : ℕ → Field) (hf : ∀ i, Continuous (F i))
    {t : ℝ} (ht : |t| ≤ 1) :
    avg (fun x => poly n (fun i => F i x) t ^ 2) ≤
      n * ∑ i ∈ range n, avg (fun x => F i x ^ 2) := by
  have hh (i : ℕ) : Continuous (fun x => F i x ^ 2) := (hf i).pow _
  rw [← avg_sum _ _ hh,← avg_const]
  refine avg_le ((cont_poly n F hf t).pow _) (continuous_const.mul
    (continuous_finsetSum _ (fun i _ => hh i))) (fun x _ => poly_sq ht _ _)

namespace Panel
variable {v : Panel} {B : ℕ → ℤ}

lemma check_bound (hf : v.grid.Fits v.u) {i : ℕ} {r : ℤ} (hc : v.check i r = true) :
    avg (fun x => v.part i x ^ 2) ≤ (r:ℝ) * (D:ℝ)^4 / 10^24 := by
  have hh := hf.test (freq v.hi v.lo) i (B:=r*(D^2)^2*10^7) hc
  unfold part
  rw [M_cast] at hh
  push_cast at hh
  linarith only [hh]

lemma residual_avg (hf : v.grid.Fits v.u) (hu : v.u.length ≤ 4)
    (hc : ∀ i < 7, v.check i (B i) = true) {t : ℝ} (ht : |t| ≤ 1) :
    avg (fun x => v.R t x ^ 2) ≤ 7 * ((∑ i ∈ range 7, B i : ℤ):ℝ) / 10^24 := by
  have h := avg_poly_sq 7 v.part (hf.cont (freq v.hi v.lo)) ht
  have hh := sum_le_sum (s:=range 7)
    (fun i hi => check_bound hf (hc i (mem_range.mp hi)))
  have he : (fun x => poly 7 (fun i => v.part i x) t ^ 2) =
      fun x => (D:ℝ)^4 * v.R t x^2 := by
    ext x
    rw [v.expand hu]
    ring
  rw [he,avg_const] at h
  rw [← sum_div,← sum_mul,← Int.cast_sum] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (D:ℝ)^4 by rw [D_cast]; positivity)
  rw [Nat.cast_ofNat] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 7)).trans_eq (by ring))

end Panel
end Tangential.Certificate
