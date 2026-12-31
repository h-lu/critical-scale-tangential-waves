module
public import Proofs.HalfGap.Flux

/-! Zero half-line energy of the pulse derivative and cancellation against sectionwise perpendicular variations. -/
@[expose] public noncomputable section
namespace Tangential.HalfGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open Ends Deformation

variable {U f : Field} {v : Jet}

lemma from_flux (hu : Matched U) (hm : StrongMode none U 0 f) (hv : CellForm none v)
    (ht : Tendsto (fun e => ∫ p in slab 1, Ends.mult (v.1*dy f) (low e) p)
      (𝓝[>] 0) (𝓝 0)) : (∫ x in Ends.H, cross U (jet f) v x) = 0 := by
  have hh : Tendsto rate atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨rate_lim,Eventually.of_forall rate_pos⟩
  have hl := (ht.comp hh).neg
  rw [neg_zero] at hl
  exact tendsto_nhds_unique
    (cut_lim (integrable_cross (plane_strip hm.form).2 (plane_strip hv).2 hu))
    (hl.congr fun n => (plane_flux hu hm hv n).symm)

lemma plane_green (hu : Matched U) (hm : StrongMode none U 0 f)
    (hf : SmoothRapid f) (ht : ∀ s, f (s,0) = 0)
    (hv : CellForm none v) (ho : Orth Ends.H f v.1) :
    (∫ p in Ends.H, cross U (jet f) v p) = 0 := by
  apply from_flux hu hm hv
  obtain ⟨K,h,_⟩ := thin 1
  refine thin_pair h
    (hv.2.1.1.1.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) hf ht ?_
  filter_upwards [ho] with z hz h1 using hz h1.1

lemma plane_null (hu : Matched U) (hm : StrongMode none U 0 f)
    (hf : SmoothRapid f) (ht : ∀ s, f (s,0) = 0) : Q Ends.H U (jet f) = 0 := by
  rw [q_cross]
  apply from_flux hu hm hm.form
  obtain ⟨K,h,_⟩ := thin 1
  have hi := (((hf.divided 0).decay.prod hf.y.decay).on_slab 1).integrable
  apply (thin_zero h (l:=1) hi).congr
  intro e
  apply integral_congr_ae
  filter_upwards with p
  have he := mul_divided 0 hf p.1 p.2
  rw [ht,sub_zero,sub_zero] at he
  simp only [jet,Pi.mul_apply,mult_val]
  change _ = f (p.1,p.2) * dy f p * low e p.2
  rw [← he,Prod.mk.eta]
  ring

end Tangential.HalfGap

