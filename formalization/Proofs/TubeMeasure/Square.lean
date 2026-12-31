module
public import Proofs.TubeMeasure.Transport

/-! Square integrability in physical coordinates, in a full panel and in almost every normal fiber. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

open Wall
variable {g : Geometry} {h : ℝ} {f : Field}

lemma zone_l2 (hg : g.Admissible) (hf : L g.Ω f) : L (zone g) f :=
  hf.mono_measure (Measure.restrict_mono (zone_subset hg) le_rfl)

lemma outside_l2 (hf : L g.Ω f) : L (outside g) f :=
  hf.mono_measure (Measure.restrict_mono (show outside g ⊆ g.Ω from fun _ hx => hx.1) le_rfl)

lemma split_mass (hg : g.Admissible) (hf : L g.Ω f) :
    sqMass g.Ω f = sqMass (zone g) f + sqMass (outside g) f := by
  unfold sqMass
  rw [partition hg,setIntegral_union (separate g) (outside_measurable hg)
    (zone_l2 hg hf).integrable_sq (outside_l2 hf).integrable_sq]

lemma slice_l2 (hf : L (panel g h) f) :
    ∀ᵐ y ∂volume.restrict (Ico 0 g.ell),
      MemLp (fun s => f (y,s)) 2 (volume.restrict (normalSet g h)) := by
  unfold L at hf
  rw [panel_prod] at hf
  filter_upwards [hf.integrable_sq.prod_right_ae,hf.aestronglyMeasurable.prodMk_left] with y hy hm
  exact (memLp_two_iff_integrable_sq hm).mpr hy

namespace Tube
variable (b : Tube g h)
include b

lemma pull_integrable (hf : IntegrableOn f (zone g)) :
    IntegrableOn (f ∘ chart g h) (panel g h) := by
  obtain ⟨d,hd,hb⟩ := factor_lower b.geo
  have he := (b.integrable f).mp hf
  have hp := mul_pos b.pos hd
  refine (he.norm.const_mul (h*d)⁻¹).mono'
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving b.nonsingular) ?_
  filter_upwards [ae_restrict_mem panel_measurable] with p hn
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_of_pos b.pos,
    abs_of_pos (factor_pos b.geo (panel_subset hn))]
  rw [le_inv_mul_iff₀ hp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb h p (panel_subset hn)) b.pos.le)
    (abs_nonneg _)

lemma pull_l2 (hf : L g.Ω f) : L (panel g h) (g.tubeField h f) := by
  have ht := zone_l2 b.geo hf
  exact (memLp_two_iff_integrable_sq
    (ht.aestronglyMeasurable.comp_quasiMeasurePreserving b.nonsingular)).mpr
    (b.pull_integrable ht.integrable_sq)

lemma fibers (hf : L g.Ω f) :
    ∀ᵐ y ∂volume.restrict (Ico 0 g.ell),
      MemLp (fun s => g.tubeField h f (y,s)) 2 (volume.restrict (normalSet g h)) :=
  slice_l2 (b.pull_l2 hf)

end Tube

end Tangential.TubeMeasure
