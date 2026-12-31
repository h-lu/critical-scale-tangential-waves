module
public import Proofs.PhaseOrbit.Lift

/-! Smooth averages, common angular and critical representations and phase invariance. -/
@[expose] public noncomputable section
namespace Tangential.PhaseOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

def mean (u v : Data) (p : Point) := pair (some tau) (wave u p) (wave v p) / tau

def coeff (u : Data) := PhaseMass.mass tau (lift 1 u)

variable (hs : Stable U) (hu : Family U u) (hv : Family U v)
include hs hu

lemma circle_bundle : PhaseMass.Bundle U tau (lift 1 u) :=
  bundle hs hu tau_pos (one_mul _)

lemma coeff_ae (hp : p ∈ U) :
    (coeff u p : Field) =ᵐ[volume.restrict (region (some tau))] wave u p := by
  have he : PhaseMass.field (lift 1 u) p = wave u p := by
    funext z; simp only [PhaseMass.field,lift,wave,one_mul]
  rw [← he]
  exact (circle_bundle hs hu).ae hp

lemma coeff_smooth (hp : p ∈ U) : ContDiffAt ℝ ∞ (coeff u) p :=
  (circle_bundle hs hu).smooth_mass.contDiffAt (hu.opened.mem_nhds hp)

include hv

lemma mean_eq (hp : p ∈ U) : mean u v p = ⟪coeff u p, coeff v p⟫ / tau := by
  rw [pair_of_ae (coeff_ae hs hu hp) (coeff_ae hs hv hp)]
  rfl

lemma mean_smooth (hp : p ∈ U) : ContDiffAt ℝ ∞ (mean u v) p := by
  refine (((coeff_smooth hs hu hp).inner ℝ (coeff_smooth hs hv hp)).div_const tau).congr_of_eventuallyEq ?_
  filter_upwards [hu.opened.mem_nhds hp] with q hq using mean_eq hs hu hv hq

lemma mean_load (b : Frame c c.LStar) (hp : p ∈ U) :
    mean u v p = ⟪load c u p, load c v p⟫ / c.LStar := by
  rw [pair_of_ae (load_ae b hs hu hp) (load_ae b hs hv hp),
    pair_stretch (wave_core hs hu hp).l2 (wave_core hs hv hp).l2
      b.lines.kStar_pos b.lines.critical_period,mean]
  conv_lhs => rhs; rw [← b.lines.critical_period]
  ring_nf

lemma mean_invariant (hp : p ∈ U) (α : ℝ) :
    mean u v (sweep p α) = mean u v p := by
  have he (u : Data) : wave u (sweep p α) = shift (wave u p) α := by
    funext z; simp only [wave,shift,sweep_add]
  rw [mean,mean,he,he]
  exact congrArg (· / tau) ((Turn.rotate α).pair_eq tau_pos (wave_core hs hu hp)
    (wave_core hs hv hp))

omit hs hu hv in
lemma mean_comm (u v : Data) (p : Point) : mean u v p = mean v u p := by
  rw [mean,mean,pair_comm]

end Tangential.PhaseOrbit
