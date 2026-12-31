module
public import Proofs.Rectangle.Mode

/-! Integration by parts uses zero normal derivative of the cosine.
There is no boundary hypothesis on the test field. -/
public noncomputable section
namespace Tangential.Rect
open MeasureTheory Real Set
variable {f : Field}

lemma swap_J (f : Field) : J (swapField f) = J f :=
  setIntegral_prod_swap (μ:=volume) (ν:=volume) seg seg f

lemma swap_e (a : Idx) : swapField (e a) = e a.swap := by
  ext p
  simp [e,swapField,mul_comm]

lemma zero_J (hf : ContDiff ℝ 1 f) (hz : ∀ y, f (1,y) = f (0,y)) :
    J (dx f) = 0 := by
  have hc := (contDiff_dx (m:=0) hf (by decide)).continuous
  rw [← swap_J]
  have h := int (f:=swapField (dx f)) (hc.comp (continuous_snd.prodMk continuous_fst))
  refine (setIntegral_prod (μ:=volume) (ν:=volume) _ (s:=seg) (t:=seg) h).trans ?_
  have hs (y : ℝ) : (∫ x in seg, swapField (dx f) (y,x)) = 0 := by
    rw [seg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    have hi := (hc.comp ((continuous_id' (X:=ℝ)).prodMk (continuous_const (y:=y)))).intervalIntegrable
      (μ:=volume) 0 1
    have hd (x : ℝ) : HasDerivAt (fun s => f (s,y)) (dx f (x,y)) x :=
      slice_x (hf.differentiable (by decide)) (x,y)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi).trans
      (sub_eq_zero.mpr (hz y))
  simp only [hs,integral_zero]

lemma e_dx (a : Idx) : dx (e a) = fun p =>
    -sin (a.1*(π*p.1)) * (a.1*π) * C a.2 p.2 := by
  ext p
  have h := ((((hasDerivAt_id' p.1).const_mul π).const_mul (a.1:ℝ)).cos).mul_const (C a.2 p.2)
  rw [mul_one] at h
  exact h.deriv

lemma e_xx (a : Idx) : dx (dx (e a)) = (-((a.1:ℝ)^2*π^2)) • e a := by
  ext p
  rw [e_dx]
  have h := (((((hasDerivAt_id' p.1).const_mul π).const_mul (a.1:ℝ)).sin.neg).mul_const
    (a.1*π)).mul_const (C a.2 p.2)
  refine h.deriv.trans ?_
  simp only [e,C,Pi.smul_apply,smul_eq_mul]
  ring

lemma green_x (hf : ContDiff ℝ 2 f) (a : Idx) :
    M (dx (e a)) (dx f) = (a.1:ℝ)^2*π^2*M (e a) f := by
  have hd : ContDiff ℝ 1 (dx (e a)*f) :=
    (contDiff_dx (smooth a) (by decide)).mul (hf.of_le (by decide))
  have he := zero_J hd (fun y => by simp [e_dx,sin_nat_mul_pi])
  rw [dx_mul (diff_dx (smooth a)) (hf.differentiable (by decide)),e_xx,smul_mul_assoc,
    J_add (((cont a).mul hf.continuous).const_smul _)
      ((diff_dx (smooth a)).continuous.mul (diff_dx hf).continuous),J_smul] at he
  unfold M
  linarith only [he]

lemma green_y (hf : ContDiff ℝ 2 f) (a : Idx) :
    M (dy (e a)) (dy f) = (a.2:ℝ)^2*π^2*M (e a) f := by
  have hh := green_x (smooth_swap hf) a.swap
  rw [← swap_e,dx_swap,dx_swap] at hh
  change J (swapField (dy (e a)*dy f)) = (a.2:ℝ)^2*π^2*J (swapField (e a*f)) at hh
  rw [swap_J,swap_J] at hh
  exact hh

lemma green (hf : ContDiff ℝ 2 f) (k : ℝ) (a : Idx) :
    K k (e a) f = val k a * M (e a) f := by
  rw [K,green_x hf,green_y hf,val]
  have hp := pi_pos
  field_simp

end Tangential.Rect
