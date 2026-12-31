module
public import Proofs.PhaseBracket.Descent
public import Waves.Converse

/-! Uniform estimates of the integrated bracket on the entire disk. -/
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

abbrev bandD := PhaseWindow.disk
abbrev interior := PhaseInterior.patch

lemma bracket_bound (hu : PhaseLine.Uniform U I 0 F) (hv : PhaseLine.Uniform U I n G) :
    PhaseLine.Uniform U I n (fun t => bracket (F t) (G t)) := by
  refine ⟨hu.cover,(hu.family.and hv.family).mono (fun _ ht => regular ht.1 ht.2),?_⟩
  have hx := (hu.next ex).decay.mul (hv.next ey).decay
  have hy := (hu.next ey).decay.mul (hv.next ex).decay
  rw [zero_add] at hx hy
  exact hx.sub hy

variable (d : Built g c A I)

def form (t : ℝ) := area (pos d t) (mom d t)
def freq (t : ℝ) := d.K t ∘ toSpeed
def direction (t : ℝ) := PhaseBracket.speed t (freq d t)

lemma position : PhaseLine.Uniform (interior g c) I 0 (pos d) :=
  ⟨zone_patch d,d.valid.mono (fun _ ht => profile d ht),PhaseWindow.actualW d⟩

lemma conjugate : PhaseLine.Uniform (interior g c) I 0 (mom d) :=
  ⟨zone_patch d,d.valid.mono (fun _ ht => momentum d ht),PhaseMetric.actual_momentum d⟩

lemma bounded : Bounded (bandD I) 0 (form d) :=
  (bracket_bound (position d) (conjugate d)).bound

lemma smooth (ht : d.Valid t) : ContDiffOn ℝ ∞ (form d t) (interior g c) :=
  area_regular (profile d ht) (momentum d ht)

lemma invariant (ht : d.Valid t) : PhaseScalar.Basic (interior g c) (freq d t) := by
  obtain ⟨k,hk,he⟩ := realizedK d ht.1
  have hh : EqOn (freq d t) k (interior g c) := fun p hp => he _ hp.1
  refine ⟨fun p hp => (hk.smooth _ hp.1).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [(opened d.geo c).mem_nhds hp] with y hy using hh hy
  intro p hp r
  rw [hh (stable_patch g c _ hp r),hh hp,hk.inv _ hp.1]

lemma regular_speed (ht : d.Valid t) (p) (hp : p ∈ interior g c) :
    ContDiffAt ℝ ∞ (direction d t) p :=
  smooth_speed ((invariant d ht).smooth _ hp) t

lemma flux_eq (ht : d.Valid t) (hp : p ∈ interior g c) :
    cart d t p = PhaseLaw.flux (pos d t) (mom d t) p := by
  have he : EqOn (ang d t) (theta (pos d t)) (interior g c) := by
    intro q hq
    funext s
    exact (PhaseWindow.write_angular (realizedW d ht.1) (x:=(q.1,q.2.1,s,q.2.2)) hq.1)
  exact PhaseLaw.mean_right (stable_patch g c) he hp _

end Tangential.PhaseSection
