module
public import Proofs.PowerWindow.Region

/-! Change of scale on a whole normal window for a continuous physical density. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}


def readout (g : Geometry) (ρ h y : ℝ) (p : Pt) :=
  chart g h (slot ρ h y p)

def raw (g : Geometry) (h y : ℝ) (f : Field) : Field :=
  fun p => f (chart g h (ModeChart.pair h y p))

lemma raw_int (b : Tube g h) (hf : ContinuousOn f g.Ω) (y T : ℝ) :
    IntegrableOn (raw g h y f) (normalSet g h ×ˢ Icc (-T) T) := by
  have hp : Continuous (ModeChart.pair h y) := (continuous_const.add
    (continuous_const.mul continuous_snd)).prodMk continuous_fst
  have hs : ContinuousOn (raw g h y f) (Icc (-(g.r₀/h)) (g.r₀/h) ×ˢ Icc (-T) T) :=
    hf.comp ((chart_smooth b.geo h).continuous.comp hp).continuousOn fun p h =>
      inside b _ p.1 h.1
  rw [normal_eq b]
  exact (hs.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))

lemma raw_total (b : Tube g h) (hf : ContinuousOn f g.Ω) (y T : ℝ) :
    ∫ p in normalSet g h ×ˢ Icc (-T) T, raw g h y f p = box h T (marginal g h f) y := by
  have hi := raw_int b hf y T
  change Integrable _ ((volume.prod volume).restrict _) at hi
  rw [← Measure.prod_restrict] at hi
  change (∫ p, raw g h y f p ∂(volume.prod volume).restrict _) = _
  rw [← Measure.prod_restrict,integral_prod_symm _ hi]
  rfl

def measured (g : Geometry) (ρ h y Z : ℝ) (f : Field) (p : Pt) :=
  Z^2 * f (readout g ρ h y p)

lemma total (b : Tube g h) (hρ : 0 < ρ) (hf : ContinuousOn f g.Ω) (y Z T : ℝ) :
    ∫ p in region g ρ h T, measured g ρ h y Z f p = ρ^2 * amount g h y Z T f := by
  have he : measured g ρ h y Z f = fun p => Z^2 * dilate (raw g h y f) ρ⁻¹ p := rfl
  rw [he,integral_const_mul,scaled g h T hρ,WholeGap.integral_scaled
    (inv_pos.mpr hρ) (normal_open.measurableSet.prod measurableSet_Icc),
    raw_total b hf,inv_pow,inv_inv,amount]
  ring

lemma measured_int (b : Tube g h) (hρ : 0 < ρ) (hf : ContinuousOn f g.Ω) (y Z T : ℝ) :
    IntegrableOn (measured g ρ h y Z f) (region g ρ h T) := by
  rw [scaled g h T hρ]
  have hi : Integrable (raw g h y f)
      (Measure.map (WholeGap.scale ρ⁻¹) (volume.restrict (WholeGap.scale ρ⁻¹ ⁻¹'
        (normalSet g h ×ˢ Icc (-T) T)))) := by
    rw [WholeGap.scaled_measure (inv_pos.mpr hρ) (normal_open.measurableSet.prod measurableSet_Icc)]
    exact (raw_int b hf y T).integrable.smul_measure ENNReal.ofReal_ne_top
  exact (hi.comp_measurable (show Measurable (WholeGap.scale ρ⁻¹) from
    (WholeGap.home (inv_pos.mpr hρ)).measurable)).const_mul _

end Tangential.PowerWindow
