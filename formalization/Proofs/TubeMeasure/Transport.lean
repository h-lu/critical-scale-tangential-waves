module
public import Proofs.TubeMeasure.Volume

/-! From one period to the full covering strip for properties holding almost everywhere. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

open Wall
variable {g : Geometry} {h : ℝ} {P : Pt → Prop}

lemma from_panel (hg : g.Admissible) (hp : ∀ s, Function.Periodic (fun y => P (y,s)) g.ell)
    (he : ∀ᵐ p ∂μ (panel g h), P p) : ∀ᵐ p ∂μ (cover g h), P p := by
  rw [ae_restrict_iff' panel_measurable] at he
  have ht (m : ℤ) : ∀ᵐ p : Pt, (p.1+(m:ℝ)*g.ell,p.2) ∈ panel g h →
      P (p.1+(m:ℝ)*g.ell,p.2) := by
    have hq (p : Pt) : p + ((m:ℝ)*g.ell,0) = (p.1+(m:ℝ)*g.ell,p.2) :=
      Prod.ext rfl (add_zero _)
    simpa only [hq] using!
      (measurePreserving_add_right volume ((m:ℝ)*g.ell,(0:ℝ))).quasiMeasurePreserving.ae he
  rw [ae_restrict_iff' cover_open.measurableSet]
  filter_upwards [ae_all_iff.mpr ht] with p hh hx
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ico hg.length p.1 0
  rw [zsmul_eq_mul,zero_add] at hm
  exact ((hp p.2).int_mul m p.1) ▸ hh m ⟨hm,hx⟩

lemma restrict_panel (hP : ∀ᵐ p ∂μ (cover g h), P p) :
    ∀ᵐ p ∂μ (panel g h), P p :=
  hP.filter_mono (ae_mono (Measure.restrict_mono panel_subset le_rfl))

lemma panel_prod (g : Geometry) (h : ℝ) :
    μ (panel g h) =
      (volume.restrict (Ico 0 g.ell)).prod (volume.restrict (normalSet g h)) :=
  (Measure.prod_restrict _ _).symm

lemma panel_ae (hP : ∀ᵐ p ∂μ (panel g h), P p) :
    ∀ᵐ y ∂volume.restrict (Ico 0 g.ell), ∀ᵐ s ∂volume.restrict (normalSet g h), P (y,s) := by
  rw [panel_prod] at hP
  exact Measure.ae_ae_of_ae_prod hP

namespace Tube
variable (b : Tube g h)
include b

lemma pull (he : ∀ᵐ x ∂μ g.Ω, P x) :
    ∀ᵐ p ∂μ (cover g h), P (chart g h p) := by
  refine from_panel b.geo (fun s t => congrArg P (chart_period b.geo h _ _)) ?_
  exact b.ae_iff.mp (he.filter_mono (ae_mono (Measure.restrict_mono (zone_subset b.geo) le_rfl)))

lemma transfer (hi : ∀ᵐ p ∂μ (panel g h), P (chart g h p))
    (ho : ∀ᵐ x ∂μ (outside g), P x) : ∀ᵐ x ∂μ g.Ω, P x := by
  have hz := b.ae_iff.mpr hi
  rw [partition b.geo,ae_restrict_union_iff]
  exact ⟨hz,ho⟩

end Tube

end Tangential.TubeMeasure
