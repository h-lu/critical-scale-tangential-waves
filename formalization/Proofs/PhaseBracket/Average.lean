module
public import Proofs.PhaseBracket.Radial

/-! The average of the section form is determined by the radial derivative of the flux. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

open PhaseAverage

lemma orbit_int {f : Point → ℝ} (hs : Stable U) (hf : ContDiffOn ℝ ∞ f U) (hp : p ∈ U) :
    IntegrableOn (fun r => tau⁻¹ * f (sweepL r p)) (Ioo 0 tau) := by
  have hc : ContinuousOn (fun r => tau⁻¹ * f (sweepL r p)) (Icc 0 tau) :=
    continuousOn_const.mul (hf.continuousOn.comp
      (show Continuous (sweep p) from continuous_iff_continuousAt.mpr fun t =>
        (sweep_deriv p t).continuousAt).continuousOn (fun r _ => hs p hp r))
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma area_point (hu : Family U u) (hv : Family U v) (hp : p ∈ U) :
    total (vary PhaseOrbit.radial u * theta v) p - total (vary PhaseOrbit.radial v * theta u) p =
    2 * PhaseScalar.level p * area u v p := by
  rw [total,total,← integral_sub' (PhaseLine.integrable
    ((radial_family hu).mul (angular_family hv)).param hp)
    (PhaseLine.integrable ((radial_family hv).mul (angular_family hu)).param hp),
    area,total,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => polar u v p s)

lemma average (hs : Stable U) (hu : Family U u) (hv : Family U v) (hp : p ∈ U) :
    2 * PhaseScalar.level p * rotationAverage (area u v) p =
      -fderiv ℝ (PhaseLaw.flux u v) p (PhaseOrbit.radial p) := by
  rw [flux_direction hs hu hv hp,neg_sub,
    mean_total hs (radial_family hu) (angular_family hv) hp,
    mean_total hs (radial_family hv) (angular_family hu) hp]
  simp only [rotationAverage,avg]
  rw [← integral_sub (orbit_int hs
    (total_smooth ((radial_family hu).mul (angular_family hv)).param) hp)
    (orbit_int hs (total_smooth ((radial_family hv).mul (angular_family hu)).param) hp),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  dsimp only
  rw [← mul_sub,show sweepL r p = sweep p r from rfl,
    area_point hu hv (hs _ hp r),PhaseScalar.level_sweep]
  ring

end Tangential.PhaseBracket
