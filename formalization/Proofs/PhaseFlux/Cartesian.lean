module
public import Proofs.PhaseAverage.Circle

/-! The physical flux on the Cartesian phase disk and its comparison with each polynomial flux. -/
@[expose] public noncomputable section
namespace Tangential.PhaseFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseInterior PhaseBuild PhaseBound PhaseWindow PhaseUpper
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

variable {V W : ℝ → Data} 

variable (d : Built g c A I)

def pos := fun t => read (d.W t)
def mom := fun t => read (d.approx.momentum g t)
def ang := fun t => read (Tangential.angular (d.W t))
def cart (t : ℝ) := mean (mom d t) (ang d t)

def polU (n : ℕ) := PhaseStep.trunc d.coeff.u n
def polV (n : ℕ) := PhaseStep.trunc d.coeff.v n
def polA (n : ℕ) := fun t => theta (polU d n t)

lemma pol_reg (n : ℕ) (t : ℝ) :
    Regular g c (polU d n t) ∧ Regular g c (polV d n t) := by
  have h := (d.coeff.expansion.good n).trial
  exact ⟨h.profile.value t,h.momentum.value t⟩

lemma polA_eq (n : ℕ) : Near (PhaseWindow.window I)
    (angleD (approxW d n)) (fields (polA d n)) :=
  from_band d (fun t _ hx => write_angular (pol_reg d n t).1 hx)

lemma mov (n : ℕ) : PhaseLine.Uniform (PhaseInterior.patch g c) I (n+1) (mom d - polV d n) :=
  ⟨zone_patch d,d.valid.mono fun t ht =>
    (momentum d ht).sub (narrow (pol_reg d n t).2),(PhaseMetric.momentum d n).error⟩

lemma rov (n : ℕ) : PhaseLine.Uniform (PhaseInterior.patch g c) I (n+1) (ang d - polA d n) :=
  ⟨zone_patch d,d.valid.mono fun t ht =>
    (PhaseInterior.angular d ht).sub (narrow (pol_reg d n t).1.angular),
    (((compareW d n).angle d.geo).near_right (polA_eq d n)).error⟩

lemma actual_angle : PhaseLine.Uniform (PhaseInterior.patch g c) I 0 (ang d) :=
  ⟨zone_patch d,d.valid.mono fun _ ht => PhaseInterior.angular d ht,
    angle_rapid d.geo (actualW d)⟩

lemma truncated (n : ℕ) : PhaseLine.Uniform (PhaseInterior.patch g c) I 0 (polV d n) :=
  ⟨zone_patch d,Eventually.of_forall fun t => narrow (pol_reg d n t).2,rapidV d n⟩

lemma basic (ht : d.Valid t) : PhaseScalar.Basic (PhaseInterior.patch g c) (cart d t) :=
  ⟨fun _ hp => mean_smooth (stable_patch g c) (momentum d ht) (PhaseInterior.angular d ht) hp,
    fun _ hp => mean_invariant (stable_patch g c) (momentum d ht) (PhaseInterior.angular d ht) hp⟩

lemma flux (q : KPoint) (t : ℝ) :
    cart d t (atZero q) = d.approx.flux g t q := by
  rcases q with ⟨ρ,y,j⟩
  simp only [cart,mom,ang,atZero,mean,pair,region,wave,polar_sweep,
    PhaseInterior.read,Approximation.flux,Built.approx]

end Tangential.PhaseFlux
