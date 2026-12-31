module
public import Proofs.Radial.Crest
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Transport of the complete monotonicity statements to exactly the
two-variable normalization in Waves.Normal. -/
@[expose] public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {f g : Line} {a r : ℝ} {W : Field}

def scaleLine (a r : ℝ) (f : Line) : Line := fun s => a * f (r*s)

lemma deriv_scaleLine (a r : ℝ) (f : Line) :
    deriv (scaleLine a r f) = scaleLine (a*r) r (deriv f) := by
  ext s
  unfold scaleLine
  rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,mul_assoc]

lemma gamma_scaleLine (a : ℝ) (hr : 0 < r) (f : Line) :
    Gamma (scaleLine a r f) = scaleLine (a*r^2) r (Gamma f) := by
  ext s
  rw [Gamma,deriv_scaleLine,deriv_scaleLine]
  by_cases hs : s = 0
  · subst s
    simp only [scaleLine,Gamma,ite_true,mul_zero]
    ring
  rw [ite_eq_right hs]
  simp only [scaleLine,Gamma,ite_eq_right (mul_ne_zero hr.ne' hs)]
  field_simp

lemma CompletelyMonotone.rescale (h : CompletelyMonotone f) (ha : 0 ≤ a) (hr : 0 < r) :
    CompletelyMonotone (scaleLine a r f) := by
  intro n
  induction n generalizing f a with
  | zero =>
    exact fun s hs => mul_nonneg ha (h 0 (r*s) (mul_nonneg hr.le hs))
  | succ n ih =>
    rw [Function.iterate_succ_apply, gamma_scaleLine a hr]
    apply ih _ (mul_nonneg ha (sq_nonneg _))
    intro i
    simpa only [Function.iterate_succ_apply] using h (i+1)

namespace Cells
variable {c : Cells}

def unitScale (c : Cells) : ℝ := (Real.sqrt c.v₀)⁻¹

lemma V_scale (c : Cells) : c.V = scaleLine (2*c.v₀⁻¹) c.unitScale c.upper := by
  ext s
  simp only [V,scaleLine,unitScale,div_eq_mul_inv]
  rw [mul_comm _ s]
  ring

lemma normalize_eq (c : Cells) (W : Field) :
    c.normalized W = c.v₀⁻¹ • dilate W c.unitScale := by
  ext x
  simp only [normalized,Pi.smul_apply,smul_eq_mul,dilate,unitScale,div_eq_mul_inv]
  rw [mul_comm _ x.1,mul_comm _ x.2,mul_comm]

lemma crest_scale (c : Cells) (W : Field) :
    crest (c.normalized W) = scaleLine c.v₀⁻¹ c.unitScale (crest W) := by
  ext s
  simp [crest,scaleLine,normalize_eq,dilate]

lemma curvature_scale (c : Cells) (h : Axial W) : crestK (c.normalized W) =
    scaleLine (c.v₀⁻¹*c.unitScale^2) c.unitScale (crestK W) := by
  ext s
  rw [normalize_eq,crestK,dy_smul,dy_dilate h.diff,dy_smul,dy_smul,dy_dilate h.dy.diff]
  simp only [Pi.smul_apply,smul_eq_mul,dilate,mul_zero,scaleLine,crestK]
  ring

namespace Lines
variable (hc : c.Lines)
include hc

lemma unitScale_pos : 0 < c.unitScale := inv_pos.mpr (Real.sqrt_pos.mpr hc.v₀_pos)

lemma unitScale_sq : c.unitScale^2 = c.v₀⁻¹ := by
  rw [unitScale,inv_pow,Real.sq_sqrt hc.v₀_pos.le]

lemma potential_complete : CompletelyMonotone (-Gamma c.V) := by
  rw [V_scale,gamma_scaleLine _ hc.unitScale_pos]
  have h := hc.isUpper.complete.rescale
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (inv_pos.mpr hc.v₀_pos).le)
      (sq_nonneg c.unitScale)) hc.unitScale_pos
  convert h using 1
  ext s
  simp [scaleLine]

lemma crest_signs (h : WaveOrPulse c.upper W) :
    (∀ s, 0 < crestK (c.normalized W) s) ∧ CompletelyMonotone (crest (c.normalized W)) ∧
    CompletelyMonotone (crestK (c.normalized W)) ∧
    CompletelyMonotone (Gamma (crest (c.normalized W)) - crestK (c.normalized W)) := by
  have hp := inv_pos.mpr hc.v₀_pos
  have hq := hc.unitScale_pos
  have ht := mul_pos hp (sq_pos_of_pos hq)
  rw [crest_scale,curvature_scale c (h.positive.axial hc.isUpper),gamma_scaleLine _ hq]
  refine ⟨fun s => mul_pos ht (h.crest_pos hc.isUpper _),
    (h.crest_complete hc.isUpper).rescale hp.le hq,
    (h.curvature_complete hc.isUpper).rescale ht.le hq,?_⟩
  convert (h.rotation_complete hc.isUpper).rescale ht.le hq using 1
  ext s
  simp [scaleLine,mul_sub]

end Lines
end Cells
end Tangential

