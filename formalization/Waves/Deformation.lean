module
public import Waves.Graph
public import Waves.Twists

/-!
# Frozen deformation and growing fields, Lemmas 12.1 and 12.2

In the two-component form domain the second jet is required to represent
the reflection of the first. Polarization against the full domain specifies
the nullspace. A uniform bound on the dimension below a positive threshold,
together with the negative and zero counts, expresses the spectral gap
without presupposing a discrete spectrum on the whole plane.
-/

@[expose] public noncomputable section
namespace Tangential.Deformation
open Set MeasureTheory Filter
open scoped Topology ContDiff

def proj (R u : Field) (z : ℝ) := ∫ s : ℝ, u (s,z) * R (s,z)
def reflect (R u : Field) : Field := fun x => 2 * proj R u x.2 * R x - u x
def unitLine (c : Cells) (f : Line) : Field :=
  fun x => f (x.1 / Real.sqrt c.v₀) / Real.sqrt (Real.sqrt c.v₀)

def Direction (c : Cells) (W R : Field) :=
  let w := c.normalized W
  ContDiff ℝ ∞ R ∧ (∀ x, 0 < R x) ∧ (∀ z, proj R R z = 1) ∧
  (∀ i j : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ x, |mixed R i j x| ≤ C*Real.exp (-a*|x.1|)) ∧
  (W = 0 → R = unitLine c c.φplus) ∧
  (W = liftLine c.w₀ → R = unitLine c c.φ) ∧
  (Varies W → ∀ z : ℝ, ∃ a : ℝ, (∀ s, dy w (s,z) = a * R (s,z)) ∧
    (a = 0 → ∃ b : ℝ, b ≠ 0 ∧ ∀ s, dy (dy w) (s,z) = b * R (s,z)))

def potential (c : Cells) (W : Field) : Field :=
  fun x => c.V x.1 - 2*c.normalized W x
def frozenQ (c : Cells) (W : Field) := form univ 1 (potential c W)
def mean (η a b : ℝ) := (1+η)/2 * a + (1-η)/2 * b

abbrev Double := Jet × Jet
def planeD (R : Field) (w : Double) :=
  CellForm none w.1 ∧ CellForm none w.2 ∧ w.2.1 =ᵐ[volume] reflect R w.1.1
def planeMass (w : Double) := sqMass univ w.1.1
def planeQ (c : Cells) (W : Field) (η : ℝ) (w : Double) :=
  mean η (frozenQ c W w.1) (frozenQ c W w.2)

abbrev CDouble := CJet × CJet
def twistD (T β : ℝ) (R : Field) (w : CDouble) :=
  TwistDomain T β w.1 ∧ TwistDomain T β w.2 ∧
  (reJet w.2).1 =ᵐ[volume] reflect R (reJet w.1).1 ∧
  (imJet w.2).1 =ᵐ[volume] reflect R (imJet w.1).1
def cMass (T : ℝ) (w : CDouble) := twistMass T w.1
def cQ (c : Cells) (W : Field) (T η : ℝ) (w : CDouble) :=
  let U := fun x => potential c W x / 2
  mean η (twistQ T U w.1) (twistQ T U w.2)

def kernel {E : Type} [AddCommGroup E] (D : E → Prop) (m q : E → ℝ) (v : E) :=
  D v ∧ 0 < m v ∧ ∀ u, D u → q (u+v) = q u + q v

def PlaneCounts (c : Cells) (W R : Field) (η : ℝ) :=
  Count ℝ (Below (planeD R) planeMass (planeQ c W η) 0) 1 ∧
  Count ℝ (kernel (planeD R) planeMass (planeQ c W η)) 1

def PeriodCounts (c : Cells) (W R : Field) (T η β : ℝ) :=
  let D := twistD T β R
  let m := cMass T
  let q := cQ c W T η
  (IntegerTwist β →
    Count ℂ (Below D m q 0) 1 ∧ Count ℂ (kernel D m q) 1 ∧
    ∀ v, kernel D m q v → ∃ a : ℂ,
      v.1.1 =ᵐ[volume.restrict (slab T)] fun x => a * (dy (c.normalized W) x : ℂ)) ∧
  (¬ IntegerTwist β → Count ℂ (Below D m q 0) 2 ∧ Count ℂ (kernel D m q) 0)

def Gap (c : Cells) (W R : Field) (η a : ℝ) :=
  (W = 0 → ¬ Directions ℝ (Below (planeD R) planeMass (planeQ c W η) a) 1) ∧
  (Pulse c.upper W → ¬ Directions ℝ (Below (planeD R) planeMass (planeQ c W η) a) 3) ∧
  (∀ L, Least W L → ∀ β : ℝ,
    let T := Real.sqrt c.v₀ * L
    ¬ Directions ℂ (Below (twistD T β R) (cMass T) (cQ c W T η) a) 3)

def SpectralDeformation (c : Cells) :=
  (∀ W, Matched (c.U W) → ∃ R, Direction c W R) ∧
  (∃ a : ℝ, 0 < a ∧ ∀ W R, Matched (c.U W) → Direction c W R →
    ∀ v, CellForm none v → (∀ᵐ z : ℝ, proj R v.1 z = 0) →
    a * sqMass univ v.1 ≤ frozenQ c W v) ∧
  (∀ W R, Matched (c.U W) → Direction c W R → ∀ η ∈ Icc (0 : ℝ) 1,
    (Pulse c.upper W → PlaneCounts c W R η) ∧
    ∀ L, Least W L → ∀ β, PeriodCounts c W R (Real.sqrt c.v₀ * L) η β) ∧
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ W R, Matched (c.U W) → c.stress W 0 ≤ c.HStar-ε → Direction c W R →
    ∀ η ∈ Icc (0 : ℝ) 1, Gap c W R η a

def localForm (u : Jet) :=
  ∀ T : ℝ, 0 < T → StripTest {x | |x.2| < T} u
def pairing (c : Cells) (W : Field) (u : Jet) (v : Field) (x : Pt) :=
  u.2.1 x * dx v x + u.2.2 x * dy v x + potential c W x * u.1 x * v x

/-- The hypothesis uses weak representatives on every finite strip.
Pointwise data are taken on the smooth representative supplied in Growing. -/
def WeakZero (c : Cells) (W R : Field) (η : ℝ) (v : Double) :=
  localForm v.1 ∧ localForm v.2 ∧ v.2.1 =ᵐ[volume] reflect R v.1.1 ∧
  ¬ (v.1.1 =ᵐ[volume] 0) ∧
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let f := pairing c W v.1 φ
    let g := pairing c W v.2 (reflect R φ)
    Integrable f ∧ Integrable g ∧ mean η (∫ x, f x) (∫ x, g x) = 0

def localN (v : Field) (t : ℝ) := l2Norm {x | |x.2-t| < 1} v
def data (R v : Field) (η z : ℝ) : Pt :=
  (proj R v z, deriv (proj R v) z - 2*η*proj (dy R) v z)
def oriented (R v : Field) (z : ℝ) : Pt :=
  let a := proj (liftLine eGauss) R
  let d := data R v 1 z
  (a z * d.1, a z*d.2 + deriv a z * d.1)
def Avoids (x y : Pt) := ∀ t ∈ Icc (0 : ℝ) 1, (1-t) • x + t • y ≠ 0

def GrowthConclusion (R v : Field) (η σ : ℝ) :=
  (∀ z, data R v η z ≠ 0) ∧
  ¬ (∃ C : ℝ, 0 < C ∧ ∀ t, localN v t ≤ C * Real.exp (σ*t)) ∧
  (η = 1 → ∀ z, Avoids (oriented R v z) (sectionData v z))

def Growing (c : Cells) :=
  let m₂ := Real.sqrt (level (LineDomain univ) (lineMass univ) (lineQ univ c.V) 2)
  ∃ σ : Line, ContinuousOn σ (Icc 0 c.HStar) ∧ (∀ H ∈ Icc 0 c.HStar, 0 < σ H) ∧
    c.μ / Real.sqrt c.v₀ < σ 0 ∧ σ 0 < min (3/2) m₂ ∧
    ∀ W R, Matched (c.U W) → Direction c W R → ∀ η ∈ Icc (0 : ℝ) 1,
    ∀ v, WeakZero c W R η v →
      let a := σ (c.stress W 0)
      (∃ C : ℝ, 0 < C ∧ ∀ t, localN v.1.1 t ≤ C*Real.exp (a*|t|)) →
      ∃ f : Field, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] v.1.1 ∧ GrowthConclusion R f η a

end Tangential.Deformation
