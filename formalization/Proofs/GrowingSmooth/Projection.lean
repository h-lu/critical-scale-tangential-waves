module
public import Proofs.GrowingSmooth.Sections

/-! The weak scalar representatives equal the actual projections at every section. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSmooth
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest Galerkin
open Deformation

variable {f g F V R : Field} {η : ℝ} {u : Jet}

lemma on_strips_congr (hf : OnStrips f) (he : f =ᵐ[volume] g) : OnStrips g :=
  fun T hT => (hf T hT).ae_eq (ae_restrict_of_ae he)

lemma proj_congr (he : f =ᵐ[volume] g) (R : Field) :
    Deformation.proj R f =ᵐ[volume] Deformation.proj R g := by
  have hs : ∀ᵐ z, ∀ᵐ s, f (s,z) = g (s,z) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  exact hs.mono fun _ h => integral_congr_ae (h.mono fun _ ht => congrArg (· * _) ht)

namespace Realizes

lemma strips (k : Realizes V R η u F) (h : Reduced V R η u) :
    OnStrips F ∧ OnStrips (dx F) ∧ OnStrips (dy F) :=
  ⟨on_strips_congr (GrowingWeak.val h.form) k.val,on_strips_congr (GrowingWeak.fst h.form) k.fst,
    on_strips_congr (GrowingWeak.snd h.form) k.snd⟩

lemma projected (k : Realizes V R η u F) (h : Reduced V R η u) (hf : Good f) :
    Deformation.proj f F = coordM u f := by
  have hs := k.strips h
  have hc : Continuous (Deformation.proj f F) :=
    (section_product k.smooth hf.smooth hs.1 hs.2.2 hf.on_strips hf.y.on_strips).1
  exact (hc.ae_eq_iff_eq volume (h.M hf).2).mp ((proj_congr k.val.symm f).trans (h.M hf).1)

lemma sections (k : Realizes V R η u F) (h : Reduced V R η u) :
    Continuous (sectionSq F) ∧ ∀ z, MemLp (fun s => F (s,z)) 2 := by
  have hs := k.strips h
  have hh := section_product k.smooth k.smooth hs.1 hs.2.2 hs.1 hs.2.2
  refine ⟨hh.1,fun z => (memLp_two_iff_integrable_sq
    (k.smooth.continuous.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable).mpr ?_⟩
  simpa only [pow_two,Function.comp_apply] using hh.2 z

lemma data_eq (k : Realizes V R η u F) (h : Reduced V R η u) (z : ℝ) :
    data R F η z = (coordM u R z,coordD u R z - 2 * η * coordM u (dy R) z) := by
  rw [data,k.projected h h.axis,k.projected h h.axis.y,(h.first h.axis).2]

end Realizes

end Tangential.GrowingSmooth

