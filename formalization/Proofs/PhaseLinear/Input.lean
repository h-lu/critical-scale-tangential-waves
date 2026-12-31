module
public import Proofs.PhaseLinear.Slope

/-! Reading the first coefficient of each truncation in the formal expansion. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLinear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseScale PhaseLaw PhasePoly PhaseStep PhaseBuild
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v w z a B b f : Data}
  {k l : Point → ℝ} {D M W V R : ℝ → Data} {K : ℝ → Point → ℝ}

def bend (g : Geometry) := scalar (PhaseUpper.bend g) * stretchLine id

lemma metric (hg : g.Admissible) (c : Cells) :
    MP g c 1 (fun _ => 1) (PhaseUpper.metric g) (bend g) := by
  have hm := (Coeff.scalar (PhaseUpper.bend_freq hg c)).mul (Coeff.position g c)
  simpa only [pow_one] using! Inc.change (PhasePoly.Poly.const (Coeff.one g c)) hm 1

lemma quadratic {r : ℕ → Data} (h : ∀ i, Coeff g c (r i)) :
    MP g c 1 (fun _ => r 0) (trunc r 2) (r 1) := by
  rw [show (2:ℕ) = 1+1 from rfl,trunc_next,trunc_next,trunc_zero]
  let e : ℝ → Data := fun t => r 1 + t • r 2
  have he : Multipliers g c e := .add (.const (h 1)) (.shift (.const (h 2)))
  refine ⟨.const (h 0),(Inc.higher (Inc.change (PhasePoly.Poly.const (h 0))
    (h 1) 1).hi (h 2) 1).hi,e,he,by simp [e,EqOn],?_⟩
  intro t p _
  simp only [e,append,Pi.add_apply,Pi.smul_apply,smul_add,smul_smul,pow_one,pow_succ,add_assoc]

variable (d : Built g c A I)

def states := PhaseUpper.state g c (Wall.Expansion.term d.coeff.T)

lemma state :
    MP g c 1 (fun _ => PhaseScale.upper g c) (trunc (states d) 2) (states d 1) :=
  quadratic (r:=states d) (PhaseUpper.inputs d.geo d.act.lines d.coeff.trace.source).upper

lemma rate :
    KP g c 1 (fun _ => d.coeff.k 0) (trunc d.coeff.k 1) (d.coeff.k 1) := by
  rw [trunc_next,trunc_zero]
  exact Inc.change (PhasePoly.Poly.const (d.coeff.speed d.act d.geo 0))
    (d.coeff.speed d.act d.geo 1) 1

lemma positions :
    FP g c 1 (fun _ => d.coeff.u 0) (trunc d.coeff.u 1) (d.coeff.u 1) := by
  rw [trunc_next,trunc_zero]
  exact Inc.change (PhasePoly.Poly.const (d.coeff.regular d.act d.geo 0))
    (d.coeff.regular d.act d.geo 1) 1

lemma velocities :
    FP g c 1 (fun _ => d.coeff.v 0) (trunc d.coeff.v 1) (d.coeff.v 1) := by
  rw [trunc_next,trunc_zero]
  exact Inc.change (PhasePoly.Poly.const (d.coeff.momentum d.act d.geo 0))
    (d.coeff.momentum d.act d.geo 1) 1

end Tangential.PhaseLinear
