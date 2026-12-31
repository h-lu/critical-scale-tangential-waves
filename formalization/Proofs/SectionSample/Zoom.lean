module
public import Proofs.SectionSample.Offset

/-! Scaling the unit normal vector and converting to the units of the frozen section predicate. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

variable {g : Geometry} {c : Cells} {R : Field} {r : ℝ}

def zoom (r : ℝ) (R : Field) : Field := √r • dilate R r

lemma zoom_apply (r : ℝ) (R : Field) (x : Pt) :
    zoom r R x = √r * R (r*x.1,r*x.2) := rfl

lemma zoom_smooth (hr : ContDiff ℝ ∞ R) (r : ℝ) : ContDiff ℝ ∞ (zoom r R) :=
  (smooth_dilate hr r).const_smul (√r)

lemma zoom_unit (hp : 0 < r) (hu : ∀ z, proj R R z = 1) (z : ℝ) :
    proj (zoom r R) (zoom r R) z = 1 := by
  let f := fun s => R (s,r*z) * R (s,r*z)
  have he (s) : zoom r R (s,z) * zoom r R (s,z) = r*f (r*s) := by
    simp only [zoom_apply,f]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hp.le]
  have hj := Measure.integral_comp_mul_left f r
  have hf : (∫ s, f s) = 1 := hu _
  simp only [proj,he,integral_const_mul,hj,hf]
  simp [abs_of_pos hp,hp.ne']

lemma zoom_physical (hc : c.Lines) (g : Geometry) (R : Field) (y : ℝ) :
    zoom (scale g y) R = zoom (g.b c y) (rescaled c R) := by
  have hp := sqrt_pos.mpr hc.v₀_pos
  have he : c.unitScale * g.b c y = scale g y := by
    rw [Cells.unitScale,Geometry.b,inv_mul_cancel_left₀ hp.ne']
    rfl
  have hm : √(g.b c y) * √c.unitScale = √(scale g y) := by
    rw [mul_comm,← Real.sqrt_mul hc.unitScale_pos.le,he]
  funext x
  simp only [zoom_apply,rescaled,dilate,Pi.smul_apply,smul_eq_mul,← mul_assoc,hm,he]

lemma zoom_estimate (hr : ContDiff ℝ ∞ R) {i j : ℕ} {C a b : ℝ}
    (hC : 0 < C) (hb : ∀ p, |mixed R i j p| ≤ C * exp (-1*|p.1|))
    (ha : 0 < a) (hl : a ≤ r) (hu : r ≤ b) (x : Pt) :
    |mixed (zoom r R) i j x| ≤ √b * (b^(i+j) * C) * exp (-a*|x.1|) := by
  have hp := ha.trans_le hl
  have h := hb (r*x.1,r*x.2)
  rw [abs_mul,abs_of_pos hp,show (-1:ℝ) * (r * |x.1|) = -r * |x.1| by ring] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hl) (abs_nonneg _))) hC.le)
  simp only [zoom,mixed_smul,mixed_dilate hr,Pi.smul_apply,smul_eq_mul,dilate,abs_mul,
    abs_of_pos (sqrt_pos.mpr hp),abs_of_pos (pow_pos hp (i+j)),mul_assoc]
  have := hp.trans_le hu
  exact mul_le_mul (Real.sqrt_le_sqrt hu) (mul_le_mul
    (pow_le_pow_left₀ hp.le hu _) ht (abs_nonneg _) (by positivity)) (by positivity) (by positivity)

end Tangential.SectionSample
