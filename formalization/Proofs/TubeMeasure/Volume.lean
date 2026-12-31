module
public import Proofs.TubeMeasure.Bounds

/-! Set integrals and transport of null sets through one period of the tube chart. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

open Wall
namespace Tube
variable {g : Geometry} {h : ℝ} (b : Tube g h)
include b

lemma jac (p) (hp : p ∈ panel g h) : |(matrix g h p).det| = h*factor g h p :=
  jacobian b.geo b.pos (factor_pos b.geo (panel_subset hp))

lemma volume_eq (f : Field) :
    (∫ x in zone g, f x) = ∫ p in panel g h, h * factor g h p * f (chart g h p) := by
  rw [← b.image,integral_image_eq_integral_abs_det_fderiv_smul volume panel_measurable
    (fun p _ => (chart_deriv b.geo h p).hasFDerivWithinAt) b.inj]
  refine setIntegral_congr_fun panel_measurable (fun p hp => ?_)
  rw [smul_eq_mul,b.jac p hp]

lemma integrable (f : Field) :
    IntegrableOn f (zone g) ↔
      IntegrableOn (fun p => h * factor g h p * f (chart g h p)) (panel g h) := by
  rw [← b.image,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume panel_measurable
    (fun p _ => (chart_deriv b.geo h p).hasFDerivWithinAt) b.inj]
  exact integrableOn_congr_fun (fun p hp => by rw [smul_eq_mul,b.jac p hp]) panel_measurable

lemma nonsingular : QuasiMeasurePreserving (chart g h) (μ (panel g h)) (μ (zone g)) := by
  have hm := (chart_smooth b.geo h).continuous.measurable
  let D := fun p => ENNReal.ofReal |(matrix g h p).det|
  have he : D =ᵐ[μ (panel g h)] fun p => ENNReal.ofReal (h*factor g h p) := by
    filter_upwards [ae_restrict_mem panel_measurable] with p hp
    exact congrArg ENNReal.ofReal (b.jac p hp)
  have hd : AEMeasurable D (μ (panel g h)) :=
    ((measurable_const.mul (factor_smooth b.geo h).continuous.measurable).ennreal_ofReal
      ).aemeasurable.congr he.symm
  have hp : ∀ᵐ p ∂μ (panel g h), D p ≠ 0 := by
    filter_upwards [ae_restrict_mem panel_measurable,he] with p hp ht
    rw [ht]
    exact (ENNReal.ofReal_pos.mpr (mul_pos b.pos (factor_pos b.geo (panel_subset hp)))).ne'
  refine ⟨hm.aemeasurable,?_⟩
  unfold μ
  rw [← b.image,← map_withDensity_abs_det_fderiv_eq_addHaar volume
    panel_measurable.nullMeasurableSet (fun p _ => (chart_deriv b.geo h p).hasFDerivWithinAt) b.inj]
  exact (withDensity_absolutelyContinuous' hd hp).map hm

lemma ae_iff {P : Pt → Prop} :
    (∀ᵐ x ∂μ (zone g), P x) ↔ ∀ᵐ p ∂μ (panel g h), P (chart g h p) := by
  refine ⟨fun he => b.nonsingular.ae he,fun he => ?_⟩
  rw [MeasureTheory.ae_iff,Measure.restrict_apply' panel_measurable] at he
  rw [MeasureTheory.ae_iff,Measure.restrict_apply' (zone_open b.geo).measurableSet]
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((chart_smooth b.geo h).differentiable (by simp)).differentiableOn he)
  rintro x ⟨hx,hz⟩
  rw [← b.image] at hz
  obtain ⟨p,hp,rfl⟩ := hz
  exact ⟨p,⟨hx,hp⟩,rfl⟩

end Tube

end Tangential.TubeMeasure
