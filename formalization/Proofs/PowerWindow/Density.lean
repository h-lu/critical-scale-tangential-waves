module
public import Proofs.PowerWindow.Integral

/-! The physical wall bounds the weighted wave and both Cartesian derivative components pointwise. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

open ModeChart

def density (g : Geometry) (ρ h y Z : ℝ) (u : Field) (k : ℝ) (f : Field) :=
  measured g ρ h y Z (PowerSelect.energy g h u k f)

lemma smooth_loc (P : Wall.Layer.Patch g) (Z : ℝ) (hf : ContDiffOn ℝ ∞ f g.closed) :
    ContDiff ℝ ∞ (localized P Z f) := (P.mul_smooth hf).smooth.const_smul Z

lemma smooth_wave (P : Wall.Layer.Patch g) (hf : ContDiffOn ℝ ∞ f g.closed) (ρ h y Z : ℝ) :
    ContDiff ℝ ∞ (wave P ρ h y Z f) :=
  smooth_pull (show ContDiff ℝ ∞ (g.tubeField h (localized P Z f)) from
    (smooth_loc P Z hf).comp (chart_smooth P.geo h)) _ _ _

lemma wave_mass (P : Wall.Layer.Patch g) (hh : 0 < h) (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ ∞ f g.closed) (y Z T : ℝ) :
    ∫ p in region g ρ h T, wave P ρ h y Z f p ^ 2 =
      ρ^2 * amount g h y Z T (fun x => f x ^ 2) := by
  rw [← total (f:=fun x => f x^2) ⟨P.geo,hh⟩ hρ (((hf.mono subset_closure).continuousOn).pow 2)]
  refine setIntegral_congr_fun region_meas fun p hp => ?_
  rw [wave_eq P (region_cover y hp),mul_pow]
  rfl

lemma lower (P : Wall.Layer.Patch g) (hh : 0 < h) (hw : Confining g h u k t)
    (hp : slot ρ h y p ∈ cover g h) (Z : ℝ) (f : Field) :
    (h*dx (localized P Z f) (readout g ρ h y p))^2 +
    (h*dy (localized P Z f) (readout g ρ h y p))^2 +
    (1 + t*|ρ⁻¹*p.1|)*wave P ρ h y Z f p ^ 2 ≤ density g ρ h y Z u k f p := by
  have hu := zone_subset P.geo (maps P.geo hp)
  have he := lower_density hw f _ hu
  have hd := TubeMeasure.distance P.geo hp
  rw [hd,abs_mul,abs_of_pos hh,show (slot ρ h y p).2 = ρ⁻¹*p.1 from rfl,
    show t*(h*|ρ⁻¹*p.1|)/h = t*|ρ⁻¹*p.1| by field_simp] at he
  have hg := ModePeak.germ P hp f
  rw [density,measured,readout,localized,dx_smul,dy_smul,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,Wall.local_dx hg,Wall.local_dy hg,wave_eq P hp,
    show g.tubeField h f (slot ρ h y p) = f (chart g h (slot ρ h y p)) from rfl]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (sq_nonneg Z))

lemma weighted (P : Wall.Layer.Patch g) (hh : 0 < h) (hw : Confining g h u k t)
    (hp : slot ρ h y p ∈ cover g h) (Z : ℝ) (f : Field) :
    (1 + t*|ρ⁻¹*p.1|)*wave P ρ h y Z f p ^ 2 ≤ density g ρ h y Z u k f p :=
  le_add_of_nonneg_left (by positivity) |>.trans (lower P hh hw hp Z f)

end Tangential.PowerWindow
