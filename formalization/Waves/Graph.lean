module
public import Waves.Normal

/-!
# Graph space and stress variation, Section 4

The domain of the even linearization records all weak derivatives up to
order two, with the mixed derivative shared. Equality of solutions of an
inhomogeneous linear problem is modulo null sets in the function entry.
-/

@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

abbrev GraphJet := Jet × Field × Field × Field
def graphJet (v : Field) : GraphJet :=
  ((v,dx v,dy v),dx (dx v),dx (dy v),dy (dy v))
def secondS (v : GraphJet) : Jet := (v.1.2.1,v.2.1,v.2.2.1)
def secondZ (v : GraphJet) : Jet := (v.1.2.2,v.2.2.1,v.2.2.2)

def GraphDomain (v : GraphJet) :=
  (∀ j ∈ ({v.1, secondS v, secondZ v} : Set Jet),
    WeakJet univ j ∧ PeriodJet tau j ∧ SquareJet (slab tau) j) ∧
  MemLp (fun x => x.1*v.1.1 x) 2 (volume.restrict (slab tau))

def graphNorm (v : GraphJet) :=
  let N := l2Norm (slab tau)
  N v.1.1 + N v.1.2.1 + N v.1.2.2 + N v.2.1 + N v.2.2.1 + N v.2.2.2 +
    N (fun x => x.1*v.1.1 x)

def angleChange (W : Field) (L : ℝ) : Field := fun x => W (x.1,x.2*L/tau)
def periodResidualDerivative (V : Line) (F : Field) (L : ℝ) (v : GraphJet) (d : ℝ) : Field :=
  fun x => -v.2.1 x - (tau/L)^2 * v.2.2.2 x +
    (2*V x.1-2*F x)*v.1.1 x + 2*(tau/L)^2*(d/L)*dy (dy F) x

def stressDerivative (V : Line) (F : Field) (L : ℝ) (v : GraphJet) (d : ℝ) :=
  (∫ x in slab tau, dx F x * v.1.2.1 x - (tau/L)^2 * dy F x * v.1.2.2 x +
      (2*V x.1*F x - F x ^ 2) * v.1.1 x + (tau/L)^2*(d/L)*dy F x ^ 2) / tau

def LinearStressPair (V : Line) (F : Field) (L : ℝ) (f : Field) (r : ℝ)
    (v : GraphJet) (d : ℝ) :=
  GraphDomain v ∧ EvenZ v.1.1 ∧
  periodResidualDerivative V F L v d =ᵐ[volume.restrict (slab tau)] f ∧
  stressDerivative V F L v d = r

def StressIso (V : Line) (F : Field) (L : ℝ) :=
  ∃ C : ℝ, 0 < C ∧
    (∀ v, GraphDomain v → EvenZ v.1.1 → ∀ d : ℝ,
      let f := periodResidualDerivative V F L v d
      let r := stressDerivative V F L v d
      MemLp f 2 (volume.restrict (slab tau)) ∧
      l2Norm (slab tau) f + |r| ≤ C * (graphNorm v + |d|) ∧
      graphNorm v + |d| ≤ C * (l2Norm (slab tau) f + |r|)) ∧
    ∀ f : Field, MemLp f 2 (volume.restrict (slab tau)) → Period f tau → EvenZ f →
    ∀ r : ℝ, ∃ v d, LinearStressPair V F L f r v d ∧
      ∀ v' d', LinearStressPair V F L f r v' d' →
        v'.1.1 =ᵐ[volume.restrict (slab tau)] v.1.1 ∧ d' = d

/-- Mean-square trace from within a strip, also applicable on a half-plane.
The integral uses a strip of width e at an endpoint t. -/
def ZTrace (S : Set Pt) (v : Field) (t : ℝ) (f : Line) :=
  MemLp f 2 ∧ Tendsto
    (fun e : ℝ => sqMass {x ∈ S | |x.2-t| < e} (v-liftLine f) / e)
    (𝓝[>] 0) (𝓝 0)

def kEnd (W : Field) (l : ℝ) : Line := fun s => dy (dy W) (s,l)
def StripTest (S : Set Pt) (v : Jet) := WeakJet S v ∧ Confined S v
def StripPairing (U : Field) (S : Set Pt) (v : Jet) (φ : Field) :=
  ∫ x in S, v.2.1 x * dx φ x + v.2.2 x * dy φ x + 2 * U x * v.1 x * φ x

def CrestConstraint (W : Field) (S : Set Pt) (v : Jet) :=
  ∃ f, ZTrace S v.1 0 f ∧ (∫ s, crestK W s * f s) = 0
def TroughConstraint (W : Field) (l : ℝ) (v : Jet) :=
  ∃ f, ZTrace (slab l) v.1 l f ∧ (∫ s, kEnd W l s * f s) = 0

def halfRegion : Option ℝ → Set Pt
  | none => {x | 0 < x.2}
  | some l => slab l
def fluxTerm (W φ : Field) (d : ℝ) : Option ℝ → ℝ
  | none => 0
  | some l => d * ∫ s, kEnd W l s * φ (s,l)

namespace Cells
variable (c : Cells)

/-- Weak conormal equation: at 0 the derivative is zero, at a finite
right end the only boundary functional is a scalar times the prescribed k_l. -/
def ConvexKernel :=
  ∀ W : Field, ∀ l : Option ℝ,
    ((l = none ∧ Pulse c.upper W ∧ Centered W) ∨
      ∃ L, Wave c.upper W L ∧ l = some (L/2)) →
    let S := halfRegion l
    ∀ v, StripTest S v → (∀ᵐ x ∂volume.restrict S, v.1 (-x.1,x.2) = v.1 x) →
      CrestConstraint W S v →
      (∃ d : ℝ, ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        StripPairing (c.U W) S v φ = fluxTerm W φ d l) →
      v.1 =ᵐ[volume.restrict S] 0

def StressLinearization :=
  (∀ W L, Wave c.upper W L → StressIso c.upper (angleChange W L) L) ∧
  ∀ W, Pulse c.upper W → ∀ v, CellKernel none (c.U W) v ↔ ∃ a : ℝ, v = a • dy W

def TraceConstraints :=
  ∀ W L, Wave c.upper W L →
    let l := L/2
    let S := slab l
    let q := form S 1 (fun x => 2*c.U W x)
    let D := fun v => StripTest S v ∧ CrestConstraint W S v ∧ TroughConstraint W l v
    D (dy W,dx (dy W),dy (dy W)) ∧
    ∀ v, D v → 0 ≤ q v ∧
      (q v = 0 ↔ ∃ a : ℝ, v.1 =ᵐ[volume.restrict S] a • dy W)

end Cells
end Tangential
