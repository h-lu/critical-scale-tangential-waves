module
public import Proofs.SectionCut.Lower

/-! Uniform control after division by the positive section length at every point of the cover. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {ι : Type*} {F : ι → Field} {f : Field} {a : ℝ}

def unitize (f : Field) : Field := fun p => invLength (sectionSq f) p.2 * f p

lemma unitize_shift (f : Field) (z : ℝ) :
    shift (unitize f) z = unitize (shift f z) := rfl

lemma unitize_chart (f : Field) (z : ℝ) : NormalizedNear f (unitize f) z :=
  ⟨1,abs_one,Eventually.of_forall fun _ _ => (one_mul _).symm⟩

lemma unitize_smooth (hf : SmoothRapid f) (hl : ∀ z, 1/2 ≤ size f z) :
    ContDiff ℝ ∞ (unitize f) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s,z⟩
  exact (unitize_chart f z).smooth hf (sqrt_pos.mp ((half_pos one_pos).trans_le (hl z))) s

lemma unitize_unit (f : Field) (z : ℝ) (hl : 1/2 ≤ size f z) :
    proj (unitize f) (unitize f) z = 1 := by
  have hp := sqrt_pos.mp ((half_pos one_pos).trans_le hl)
  let a := invLength (sectionSq f) z
  have he (s) : unitize f (s,z) * unitize f (s,z) = a^2 * (f (s,z)*f (s,z)) := by
    exact (mul_mul_mul_comm a _ a _).trans (by rw [sq])
  simp only [proj,he,integral_const_mul]
  change (√(sectionSq f z))⁻¹^2 * sectionSq f z = 1
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma rapid_shift (hf : SmoothRapid f) (z : ℝ) : SmoothRapid (shift f z) := by
  refine ordered (fun _ => smooth_shift hf.smooth _) (fun i j b hb => ?_)
  obtain ⟨C,hC,hk⟩ := (hf (i+j)).mixed b hb
  refine ⟨C,hC,fun _ p => ?_⟩
  dsimp only
  rw [mixed_shift hf.smooth]
  exact hk () (p.1,p.2+z)

def offsets (F : ι → Field) (x : ι × ℝ) := shift (F x.1) x.2

lemma offsets_iff (hs : ∀ i, ContDiff ℝ ∞ (F i)) :
    Control (-a) F ↔ EstimateAt ⊤ a (offsets F) := by
  constructor
  · intro h i j
    obtain ⟨C,hC,hb⟩ := h.mixed_est i j
    refine ⟨C,hC,Eventually.of_forall fun x s => ?_⟩
    rw [offsets,mixed_shift (hs _),shift,zero_add]
    exact hb _ _
  intro h
  refine ordered hs (fun i j => ?_)
  obtain ⟨C,hC,hb⟩ := h i j
  refine ⟨C,hC,fun n p => ?_⟩
  have hh := eventually_top.mp hb (n,p.2) p.1
  rw [offsets,mixed_shift (hs _),shift,zero_add] at hh
  exact hh

lemma unitize_control (ha : 0 < a) (hf : Control (-a) F)
    (hr : ∀ n, SmoothRapid (F n)) (hl : ∀ n z, 1/2 ≤ size (F n) z) :
    Control (-a) (fun n => unitize (F n)) := by
  have hd n := unitize_smooth (hr n) (hl n)
  refine (offsets_iff hd).mpr (((offsets_iff hf.smooth).mp hf).normalize ha
    (fun x => rapid_shift (hr x.1) x.2) (fun x => smooth_shift (hd x.1) x.2)
    (half_pos one_pos) ?_ (Eventually.of_forall fun x => unitize_chart (offsets F x) 0))
  exact Eventually.of_forall fun x => (hl x.1 x.2).trans_eq (size_shift _ _).symm

end Tangential.SectionCut
