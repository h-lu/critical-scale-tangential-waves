module
public import Proofs.SmallAxis.Uniform
public import Proofs.GrowingAxis.Rate

/-! Transfer of section norms, including the factor on the differentiated axis. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {W R : Field}

lemma size_smul (f : Field) (a z : ℝ) : size (a • f) z = |a| * size f z := by
  apply (sq_eq_sq₀ (size_nonneg _ _) (mul_nonneg (abs_nonneg _) (size_nonneg _ _))).mp
  simp only [size_sq,mul_pow,sq_abs,Pi.smul_apply,smul_eq_mul,integral_const_mul]

lemma rescale_norm (hc : c.Lines) (f : Field) (z : ℝ) :
    size (rescaled c f) z = size f (c.unitScale*z) := by
  apply (sq_eq_sq₀ (size_nonneg _ _) (size_nonneg _ _)).mp
  let g (s) := f (s,c.unitScale*z)^2
  have he (s) : rescaled c f (s,z)^2 = c.unitScale*g (c.unitScale*s) := by
    simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,g,mul_pow,sq_sqrt hc.unitScale_pos.le]
  have hj := Measure.integral_comp_mul_left g c.unitScale
  simp only [size_sq,he,integral_const_mul,hj]
  simp [abs_of_pos hc.unitScale_pos,hc.unitScale_pos.ne',g]

lemma rescale_line (c : Cells) (φ : Line) :
    rescaled c (liftLine φ) = liftLine (axis c φ) := by
  rw [axis_eq]
  ext p
  simp only [rescaled,Pi.smul_apply,smul_eq_mul,Cells.unitScale,sqrt_inv,dilate,liftLine,
    GrowingAxis.stretch]

lemma dist_axis (hc : c.Lines) (R : Field) (φ : Line) (x z : ℝ) :
    size (rescaled c (shift R x) - liftLine (axis c φ)) z =
      size (R - liftLine φ) (c.unitScale*z+x) := by
  have he : rescaled c (shift R x) - liftLine (axis c φ) = rescaled c (shift (R - liftLine φ) x) := by
    rw [← rescale_line]
    ext p
    simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,liftLine,Pi.sub_apply,shift,mul_sub]
  rw [he,rescale_norm hc]
  rfl

lemma motion (hc : c.Lines) (hd : Differentiable ℝ R) (x z : ℝ) :
    size (dy (rescaled c (shift R x))) z = c.unitScale * size (dy R) (c.unitScale*z+x) := by
  have he : dy (rescaled c (shift R x)) = c.unitScale • rescaled c (shift (dy R) x) := by
    have h : Differentiable ℝ (shift R x) := hd.comp (show Differentiable ℝ (fun p : Pt => (p.1,p.2+x)) by fun_prop)
    rw [rescaled,dy_smul,dy_dilate h,dy_shift hd,rescaled,smul_comm]
  rw [he,size_smul,abs_of_pos hc.unitScale_pos,rescale_norm hc]
  rfl

end Tangential.GrowthGap

