module
public import Proofs.PhaseSection.Reaction

/-! Weighted control of the bracket after cancellation and all orders of the transport error. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

variable (d : Built g c A I)

def driven (t : ℝ) (p : Point) := fderiv ℝ (form d t) p (direction d t p)

lemma forcing (n : ℕ) :
    PhaseLine.Uniform (interior g c) I n (fun t => bracket (pos d t) (accel d t)) := by
  refine ⟨zone_patch d,d.valid.mono (fun _ ht =>
    regular (profile d ht) (accel_family d ht)),?_⟩
  have hf := PhaseDefect.force d n
  have hh := (((position d).next ey).decay.mul (hf.next (insert ex))).sub
    (((position d).next ex).decay.mul (hf.next (insert ey)))
  rw [zero_add] at hh
  refine hh.congr ?_
  filter_upwards [d.valid,hf.reg.differentiable] with t ht hd x hx
  have hp := zone_patch d (PhaseWindow.param_mem hx)
  filter_upwards [hd x hx,PhaseWindow.param.continuous.continuousAt.eventually
    ((opened d.geo c).mem_nhds hp)] with z hz hy
  exact (cancel d ht hy (s:=z.2.2.1) hz).symm

theorem transport (n : ℕ) : Bounded (bandD I) n (driven d) := by
  refine (forcing d n).bound.congr ?_
  filter_upwards [d.valid] with t ht p hp
  filter_upwards [(opened d.geo c).mem_nhds (zone_patch d hp)] with y hy
  exact (area_derivative d ht hy).symm

end Tangential.PhaseSection
