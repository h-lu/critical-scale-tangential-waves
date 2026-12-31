module
public import Proofs.CylVary.Coefficients

/-! Exact pullback of the density and the shifted form for every weak jet. -/
@[expose] public noncomputable section
namespace Tangential.CylOrder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack CylVary

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C L D e m : ℝ} {η : ℝ → ℝ} {u v : Jet} {f : Field} {i : ℕ}


def mF (d : Built g c A I₀) (η : ℝ → ℝ) (t : ℝ) (v : Jet) : Field := fun x =>
  metric d η t x * v.1 x ^ 2

def qF (d : Built g c A I₀) (η : ℝ → ℝ) (I δ L t : ℝ) (v : Jet) : Field := fun x =>
  metric d η t x * v.2.1 x ^ 2 + tangent d η t x * v.2.2 x ^ 2 +
  shifted d η I δ L t x * v.1 x ^ 2

def int (g : Geometry) (f : Field) := ∫ x in region (some g.ell), f x

lemma pull (g : Geometry) (hh : 0 < h)
    (hf : IntegrableOn f (region (some (g.ell/h)))) :
    IntegrableOn (stretch h⁻¹ f) (region (some g.ell)) ∧
      int g (stretch h⁻¹ f) = h * ∫ x in region (some (g.ell/h)), f x := by
  have he := map_stretch (inv_pos.mpr hh) (show h⁻¹*g.ell = g.ell/h by rw [div_eq_inv_mul])
  constructor
  · have hi : Integrable f (Measure.map (stretchPt h⁻¹) (volume.restrict (region (some g.ell)))) := by
      rw [he]
      exact hf.smul_measure ENNReal.ofReal_ne_top
    exact hi.comp_measurable (measurable_stretch _)
  simpa only [int,inv_inv] using integral_stretch (inv_pos.mpr hh) he f

lemma fixed_domain (g : Geometry) (hh : 0 < h) :
    CellForm (some (g.ell/h)) (stretchJet h v) ↔ CellForm (some g.ell) v :=
  form_stretch_iff hh (mul_div_cancel₀ _ hh.ne')

variable {S : CylForm.System c (g.ell/η t) (met d (η t) t) (pot d (η t) t I δ)}

lemma m_pull (hh : 0 < η t) (hv : CellForm (some g.ell) v)
    (S : CylForm.System c (g.ell/η t) (met d (η t) t) (pot d (η t) t I δ)) :
    IntegrableOn (mF d η t v) (region (some g.ell)) ∧
    int g (mF d η t v) = η t * CylForm.mass (g.ell/η t) (met d (η t) t) (stretchJet (η t) v) := by
  have he : mF d η t v = stretch (η t)⁻¹ (fun x => met d (η t) t x * (stretchJet (η t) v).1 x^2) := by
    funext x
    simp only [mF,metric,Function.comp_apply,slow,stretch_apply,stretchJet,
      LinearMap.coe_mk,AddHom.coe_mk,mul_inv_cancel_left₀ hh.ne',div_eq_inv_mul]
  rw [he]
  exact pull g hh (S.mass_int ((fixed_domain g hh).mpr hv).l2)

lemma q_pull (hh : 0 < η t) (hv : CellForm (some g.ell) v) (hl : S.offset = L) :
    IntegrableOn (qF d η I δ L t v) (region (some g.ell)) ∧
    int g (qF d η I δ L t v) = η t * S.B (stretchJet (η t) v) (stretchJet (η t) v) := by
  have he : qF d η I δ L t v = stretch (η t)⁻¹
      (S.density (stretchJet (η t) v) (stretchJet (η t) v)) := by
    funext x
    simp only [qF,tangent,shifted,metric,potential,Function.comp_apply,slow,stretch_apply,
      CylForm.System.density,CylForm.System.Z,hl,stretchJet,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hh.ne',div_eq_inv_mul]
    ring
  rw [he]
  have h := (fixed_domain g hh).mpr hv
  exact pull g hh (S.integrable h h)

end Tangential.CylOrder
