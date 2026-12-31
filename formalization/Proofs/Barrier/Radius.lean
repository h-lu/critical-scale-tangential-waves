module
public import Proofs.Barrier.Chain

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {d h : ℝ}

def R (d t : ℝ) := Real.sqrt (t^2+d^2)
def slope (d t : ℝ) := t / R d t
def round (d h t : ℝ) := h*R d (t/h)
def edge (d K h t : ℝ) := h*(d/4*Real.exp (K*t/h))

lemma R_pos (hd : 0 < d) (t : ℝ) : 0 < R d t := by unfold R;positivity

lemma R_sq (d t : ℝ) : R d t ^ 2 = t^2+d^2 := Real.sq_sqrt (by positivity)

lemma R_le (hd : 0 < d) (t : ℝ) : R d t ≤ |t| + d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [R_sq]
  nlinarith [mul_nonneg (abs_nonneg t) hd.le,sq_abs t]

lemma le_R (d t : ℝ) : d ≤ R d t := by
  apply le_of_sq_le_sq _ (show 0 ≤ R d t from Real.sqrt_nonneg _)
  rw [R_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma abs_le_R (d t : ℝ) : |t| ≤ R d t := by
  apply le_of_sq_le_sq _ (show 0 ≤ R d t from Real.sqrt_nonneg _)
  rw [R_sq,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma slope_le (hd : 0 < d) (t : ℝ) : |slope d t| ≤ 1 := by
  rw [slope,abs_div,abs_of_pos (R_pos hd t),div_le_iff₀ (R_pos hd t),one_mul]
  exact abs_le_R _ _

lemma R_smooth (hd : 0 < d) : ContDiff ℝ ∞ (R d) := by
  unfold R
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun t => by
    change (t:ℝ)^2 + d^2 ≠ 0
    positivity)

lemma R_der (hd : 0 < d) (t : ℝ) : HasDerivAt (R d) (slope d t) t := by
  have hv := (((hasDerivAt_id' t).pow 2).add_const (d^2)).sqrt (by change t^2 + d^2 ≠ 0; positivity)
  convert! hv using 1
  simp only [slope,R,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

lemma slope_der (hd : 0 < d) (t : ℝ) :
    HasDerivAt (slope d) (d^2/R d t^3) t := by
  have hp := R_pos hd t
  convert! (hasDerivAt_id' t).div (R_der hd t) hp.ne' using 1
  unfold slope
  field_simp
  linarith only [R_sq d t]

lemma round_smooth (hd : 0 < d) (h : ℝ) : ContDiff ℝ ∞ (round d h) :=
  contDiff_const.mul ((R_smooth hd).comp (contDiff_id.div_const h))

lemma round_der (hd : 0 < d) (hh : 0 < h) (t : ℝ) :
    HasDerivAt (round d h) (slope d (t/h)) t := by
  convert! ((R_der hd _).comp t ((hasDerivAt_id' t).div_const h)).const_mul h using 1
  field_simp

lemma round_second (hd : 0 < d) (h : ℝ) (t : ℝ) :
    HasDerivAt (fun x => slope d (x/h)) (d^2/(h*R d (t/h)^3)) t := by
  convert! (slope_der hd _).comp t ((hasDerivAt_id' t).div_const h) using 1
  ring

end Tangential.Wall.Barrier
