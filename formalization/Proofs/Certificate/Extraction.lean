module
public import Proofs.Certificate.Mean

/-! An integral enclosure from a digit of an integer product. -/
public noncomputable section
namespace Tangential.Certificate
open Real
variable {b s n m r : ℕ} {x y : Series}

lemma coeff_append (x y : Series) (i j : ℤ) :
    coeff i j (x++y) = coeff i j x + coeff i j y := by
  induction x with
  | nil => simp [coeff]
  | cons a x ih => simp only [List.cons_append,coeff,ih,add_assoc]

lemma coeff_row (a : Atom) (x : Series) :
    coeff 0 0 (x.map a.mul) = a.v * coeff (-a.i) (-a.j) x := by
  induction x with
  | nil => simp [coeff]
  | cons d x ih =>
    rw [List.map_cons,coeff,coeff,ih,mul_add]
    simp only [Atom.mul,Bool.and_eq_true,beq_iff_eq,add_eq_zero_iff_neg_eq,eq_comm (a:=-a.i),
      eq_comm (a:=-a.j),mul_ite,mul_zero]

lemma coeff_cons (a : Atom) (x y : Series) :
    coeff 0 0 (product (a::x) y) = a.v * coeff (-a.i) (-a.j) y +
      coeff 0 0 (product x y) := by
  change coeff _ _ (y.map a.mul ++ product x y) = _
  rw [coeff_append,coeff_row]

lemma mode_error (hr : r ≤ 4) {a : Atom} (ha : |a.i| ≤ (m:ℤ)) :
    |(M:ℝ)*avg (mode r a) - coeff (-a.i) (-a.j) (moments r m)| ≤ 10000 := by
  have hi : a.i.natAbs ≤ m := by rw [← Int.natCast_natAbs] at ha; exact_mod_cast ha
  rw [mode_avg,moments_coeff]
  simp only [neg_eq_zero,Int.natAbs_neg,hi,and_true]
  split
  · exact moment_error hr _
  norm_num

lemma Fits.average (h : Fits s n m x) (hr : r ≤ 4) :
    |(M:ℝ)*avg (waveSum r x) - coeff 0 0 (product x (moments r m))| ≤
      (weight x:ℝ) * 10000 := by
  induction x with
  | nil => simp [waveSum,re,avg,product,coeff,weight]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := fits_cons.mp h
    rw [wave_cons,avg_add (show Continuous fun p => (a.v:ℝ)*mode r a p from
      continuous_const.mul (mode_cont ..)) (wave_cont ..),avg_const,
      coeff_cons,Int.cast_add,Int.cast_mul,weight,Nat.cast_add,← Int.cast_natCast,
      Int.natCast_natAbs,Int.cast_abs,add_mul]
    have hh := mul_le_mul_of_nonneg_left (mode_error hr ha.2) (abs_nonneg (a.v:ℝ))
    rw [← abs_mul] at hh
    refine le_trans ?_ (add_le_add hh (ih hl))
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le ..)
    ring

theorem Fits.read_avg (h : Fits s n m x) (hr : r ≤ 4) (hs : 2*m < s)
    (hB : 2*(weight x:ℤ)*weight (moments r m) < digits b 1) :
    |(M:ℝ)*avg (waveSum r x) -
      Certificate.digit b (n+m) (pack b s n x * pack b s m (moments r m))| ≤
      (weight x:ℝ)*10000 := by
  have hg := moments_fits s m le_rfl r
  have hw := (h.prod hg).digit (b:=b) (i:=0) (j:=0)
    (by simp; omega) (by simp; omega) (by rw [weight_product,Nat.cast_mul,← mul_assoc]; exact hB)
  simp only [mul_zero,add_zero,Int.toNat_natCast,h.pack_product hg] at hw
  rw [hw]
  exact h.average hr

end Tangential.Certificate
