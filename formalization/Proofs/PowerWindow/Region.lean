module
public import Proofs.PowerNorm.Bound

/-! The scaled full normal interval and arclength windows, including their integration rule. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

def span (ρ T : ℝ) := Icc (-(ρ*T)) (ρ*T)
def normal (g : Geometry) (ρ h : ℝ) := (fun s => ρ⁻¹*s) ⁻¹' normalSet g h
def region (g : Geometry) (ρ h T : ℝ) := normal g ρ h ×ˢ span ρ T

lemma normal_meas : MeasurableSet (normal g ρ h) :=
  normal_open.measurableSet.preimage (measurable_const.mul measurable_id)

lemma region_meas : MeasurableSet (region g ρ h T) :=
  normal_meas.prod measurableSet_Icc

lemma region_cover (y : ℝ) (hp : p ∈ region g ρ h T) :
    slot ρ h y p ∈ cover g h := hp.1

lemma span_iff (hρ : 0 < ρ) : t ∈ span ρ T ↔ ρ⁻¹*t ∈ Icc (-T) T := by
  rw [span,mem_Icc,mem_Icc,le_inv_mul_iff₀ hρ,inv_mul_le_iff₀ hρ,mul_neg]

lemma smaller (hρ : 0 < ρ) (hT : s ≤ T) : region g ρ h s ⊆ region g ρ h T :=
  Set.prod_mono (Subset.refl _) (Icc_subset_Icc (neg_le_neg (mul_le_mul_of_nonneg_left hT hρ.le))
    (mul_le_mul_of_nonneg_left hT hρ.le))

lemma scaled (g : Geometry) (h T : ℝ) (hρ : 0 < ρ) : region g ρ h T =
    WholeGap.scale ρ⁻¹ ⁻¹' (normalSet g h ×ˢ Icc (-T) T) := by
  ext p
  change _ ∧ p.2 ∈ span ρ T ↔ _ ∧ _
  rw [span_iff hρ]
  rfl

lemma normal_inc (b : Tube g h) (hρ : 0 < ρ) :
    normal g ρ h ⊆ span ρ (g.r₀/h) := by
  intro s hs
  rw [span_iff hρ]
  exact Ioo_subset_Icc_self ((normal_eq b) ▸ (show ρ⁻¹*s ∈ normalSet g h from hs))

lemma normal_finite (b : Tube g h) (hρ : 0 < ρ) :
    volume (normal g ρ h) < ⊤ :=
  (measure_mono (normal_inc b hρ)).trans_lt isCompact_Icc.measure_lt_top

lemma region_mem (b : Tube g h) (hρ : 0 < ρ) (T : ℝ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (region g ρ h T)) := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
  exact ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    ).mono_set (Set.prod_mono (normal_inc b hρ) (Subset.refl _))

lemma on_fiber (b : Tube g h) (hρ : 0 < ρ) (t : ℝ) (hf : Continuous f) :
    MemLp (fun s => f (s,t)) 2 (volume.restrict (normal g ρ h)) := by
  have hc : Continuous (fun s => f (s,t)) := hf.comp (continuous_id.prodMk continuous_const)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hc.pow 2).integrableOn_Icc.mono_set (normal_inc b hρ))

end Tangential.PowerWindow
