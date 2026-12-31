module
public import Waves.Cells

/-!
# The bounded domain and the scaled Neumann operator

Fields have arbitrary values outside the closed domain. The Euclidean norm
in geometric formulas is mag, never the product max norm. Normal boundary
derivatives use the derivative within the closure. The form has no trace
constraint at the wall.
-/

@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped Topology ContDiff

def hOf (ε : ℝ) := ε ^ (2 / 3 : ℝ)
def third (κ : ℝ) := κ ^ (1 / 3 : ℝ)
def twoThirds (κ : ℝ) := κ ^ (2 / 3 : ℝ)
def fourThirds (κ : ℝ) := κ ^ (4 / 3 : ℝ)

/-- A local smooth defining function, with the interior on the negative side. -/
def Defines (Ω : Set Pt) (x : Pt) (f : Field) :=
  f x = 0 ∧ 0 < mag (grad f x) ∧ ∃ O : Set Pt, IsOpen O ∧ x ∈ O ∧
    ContDiffOn ℝ ∞ f O ∧ ∀ z ∈ O, z ∈ Ω ↔ f z < 0

def Classical (Ω : Set Pt) (u : Field) :=
  ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω
def Neumann (Ω : Set Pt) (u : Field) :=
  ∀ x ∈ frontier Ω, ∀ f, Defines Ω x f →
    fderivWithin ℝ u (closure Ω) x ((mag (grad f x))⁻¹ • grad f x) = 0

/-- Raw data before choosing arclength or a tubular radius. The closed
regular parametrization in the hypothesis can have variable speed. -/
def Crossing (Ω : Set Pt) (p q : Field) :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  (∀ x ∈ frontier Ω, ∃ f, Defines Ω x f) ∧
  ContDiffOn ℝ ∞ p (closure Ω) ∧ ContDiffOn ℝ ∞ q (closure Ω) ∧
  let zeroSet := {x ∈ closure Ω | q x = 0}
  IsCompact zeroSet ∧ zeroSet ⊆ Ω ∧ (∀ x ∈ zeroSet, 0 < mag (grad q x)) ∧
    ∃ f : ℝ → Pt, ContDiff ℝ ∞ f ∧ range f = zeroSet ∧ Function.Periodic f 1 ∧
      (∀ t, 0 < mag (deriv f t)) ∧ (∀ t u, f t = f u ↔ SameAngle 1 t u)

structure Geometry where
  Ω : Set Pt
  p : Field
  q : Field
  γ : ℝ → Pt
  ell : ℝ
  r₀ : ℝ

namespace Geometry
variable (g : Geometry)

def closed := closure g.Ω
def curve := {x ∈ g.closed | g.q x = 0}
def κ (y : ℝ) := mag (grad g.q (g.γ y))
def normal (y : ℝ) := (g.κ y)⁻¹ • grad g.q (g.γ y)
def tube (y r : ℝ) := g.γ y + r • g.normal y
def curvature (y : ℝ) := dot2 (deriv g.γ y) (deriv g.normal y)
def distCurve (x : Pt) := sInf ((fun a => mag (x-a)) '' g.curve)
def m : Field := fun x => g.p x + |g.q x|
def pull (u : Field) : Field := fun x => u (g.tube x.1 x.2)
def trace (u : Field) : Line := fun y => u (g.γ y)
def equal (u v : Field) := EqOn u v g.closed
def supNorm (u : Field) := supAbs g.closed u
def Size (u : Field) (B : ℝ) := Uniform g.closed u B

/-- Signed distance and arclength on a slightly larger tube than the one used
for estimates. The nearest foot is unique modulo the arclength period. -/
def Tubular :=
  0 < g.r₀ ∧ ∃ R : ℝ, g.r₀ < R ∧
    (∀ y r : ℝ, |r| < R →
      g.tube y r ∈ g.Ω ∧ g.distCurve (g.tube y r) = |r| ∧
      Real.sign (g.q (g.tube y r)) = Real.sign r ∧
      0 < 1 + g.curvature y * r ∧
      ∀ t, mag (g.tube y r - g.γ t) = |r| → SameAngle g.ell y t) ∧
    ∀ x : Pt, g.distCurve x < R → ∃ y r : ℝ, |r| < R ∧ x = g.tube y r

def Admissible :=
  IsOpen g.Ω ∧ IsConnected g.Ω ∧ Bornology.IsBounded g.Ω ∧
  (∀ x ∈ frontier g.Ω, ∃ f, Defines g.Ω x f) ∧
  ContDiffOn ℝ ∞ g.p g.closed ∧ ContDiffOn ℝ ∞ g.q g.closed ∧
  IsCompact g.curve ∧ g.curve ⊆ g.Ω ∧ g.curve = range g.γ ∧
  0 < g.ell ∧ ContDiff ℝ ∞ g.γ ∧ Function.Periodic g.γ g.ell ∧
  (∀ y t, g.γ y = g.γ t ↔ SameAngle g.ell y t) ∧
  (∀ y, mag (deriv g.γ y) = 1 ∧ 0 < g.κ y) ∧ g.Tubular

def Solution (h : ℝ) (u : Field) :=
  0 < h ∧ Classical g.Ω u ∧ Neumann g.Ω u ∧
  ∀ x ∈ g.Ω, -(h^3)*lap u x + (u x - g.p x)^2 - g.q x ^ 2 = 0

def DiffusionSolution (ε : ℝ) (u : Field) :=
  0 < ε ∧ Classical g.Ω u ∧ Neumann g.Ω u ∧
  ∀ x ∈ g.Ω, -(ε^2)*lap u x + (u x - g.p x)^2 - g.q x ^ 2 = 0

def Layer (h : ℝ) (u : Field) (B : ℝ) (M : ℕ) (θ : ℝ) :=
  0 < B ∧ 2 ≤ M ∧ θ ∈ Icc 0 1 ∧
  (∀ j : ℕ, j ≤ M → ∀ y r : ℝ, |r| < g.r₀ →
    |iteratedDeriv j (fun t => (u-g.m) (g.tube t r)) y| ≤ B * h ^ (1-θ*j)) ∧
  ∀ x ∈ g.closed, g.r₀ ≤ g.distCurve x → |u x - g.m x| ≤ |g.q x| / 2

def potential (h : ℝ) (u : Field) : Field := fun x => 2*(u x-g.p x)/h
def P (h : ℝ) (u v : Field) : Field := fun x =>
  -(h^2)*lap v x + g.potential h u x * v x
def physicalLinearization (h : ℝ) (u v : Field) : Field := fun x => h * g.P h u v x
def mass (v : Jet) := sqMass g.Ω v.1
def Q (h : ℝ) (u : Field) := form g.Ω (h^2) (g.potential h u)
def SemiStable (h : ℝ) (u : Field) := ∀ v, HOne g.Ω v → 0 ≤ g.Q h u v
def BelowLevel (h : ℝ) (u : Field) := Below (HOne g.Ω) g.mass (g.Q h u)
def Index (h : ℝ) (u : Field) (n : ℕ) := Count ℝ (g.BelowLevel h u 0) n

/-- Real smooth representatives, nonzero on Ω. Complex multiplicities of
this real self-adjoint scalar operator are the real eigenspace dimensions. -/
def Mode (h : ℝ) (u : Field) (a : ℝ) (v : Field) :=
  Classical g.Ω v ∧ Neumann g.Ω v ∧ MemLp v 2 (volume.restrict g.Ω) ∧
  0 < sqMass g.Ω v ∧ ∀ x ∈ g.Ω, g.P h u v x = a * v x

def Nullity (h : ℝ) (u : Field) (n : ℕ) := Count ℝ (g.Mode h u 0) n
def eigenvalue (h : ℝ) (u : Field) := level (HOne g.Ω) g.mass (g.Q h u)
def Spectrum (h : ℝ) (u : Field) :=
  Ordered (HOne g.Ω) g.mass (g.Q h u) (g.Mode h u) (g.eigenvalue h u)

def deficit (A : ℝ → Field) (h : ℝ) (u : Field) : Field :=
  fun x => (A h x - u x)/h
def recover (A : ℝ → Field) (h : ℝ) (w : Field) : Field := A h - h • w
def Bh (A : ℝ → Field) (h : ℝ) : Field := fun x => (A h x - g.p x)/h
def residual (A : ℝ → Field) (h : ℝ) (w : Field) : Field := fun x =>
  -(h^2) * lap w x + 2 * g.Bh A h x * w x - w x ^ 2
def DeficitSolution (A : ℝ → Field) (h : ℝ) (w : Field) :=
  0 < h ∧ Classical g.Ω w ∧ Neumann g.Ω w ∧ ∀ x ∈ g.Ω, g.residual A h w x = 0

def B₀ (V : Line) (y s : ℝ) :=
  twoThirds (g.κ y) * V (third (g.κ y) * s)
def Bmax (c : Cells) := c.B₂ * sSup (range fun y => twoThirds (g.κ y))

/-- Section 7 uses s = r/h in the upper expansion. -/
def UpperExpansion (c : Cells) (A : ℝ → Field) :=
  ∃ f : ℕ → Field, f 0 = (fun x => g.B₀ c.upper x.1 x.2) ∧
    (∀ l, ContDiff ℝ ∞ (f l) ∧ ∀ y s, f l (y+g.ell,s) = f l (y,s)) ∧
    (∀ l i j, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ y s : ℝ,
      |mixed (f l) i j (y,s)| ≤ C * (1+|s|)^N) ∧
    ∀ l i j : ℕ, ∀ b : ℝ, 0 < b → Estimate fun C h =>
      ∀ y s : ℝ, |s| ≤ 1 / Real.sqrt h →
      Real.exp (-b * |s|) * |mixed (fun z => g.Bh A h (g.tube z.1 (h*z.2)) -
        ∑ m ∈ Finset.range (l+1), h^m * f m z) i j (y,s)| ≤ C * h^(l+1)

/-- The upper state is selected without any compatibility condition on p or q at the wall. -/
def Upper (c : Cells) (A : ℝ → Field) :=
  (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
    g.Solution h (A h) ∧ ContDiffOn ℝ ∞ (A h) g.closed ∧
    g.SemiStable h (A h) ∧ g.Size (A h - g.m) (C*h) ∧
    (∀ x ∈ g.closed, a*(1 + |g.q x|/h) ≤ g.Bh A h x ∧
      g.Bh A h x ≤ C*(1 + |g.q x|/h)) ∧
    (∀ u, g.Solution h u → g.Spectrum h u ∧
      (g.SemiStable h u ↔ g.equal u (A h)) ∧
      (g.equal u (A h) ∨ ∀ x ∈ g.closed, 0 < deficit A h u x)) ∧
    (∀ w, g.DeficitSolution A h w ↔ g.Solution h (recover A h w))) ∧
  (∀ M : ℕ, 2 ≤ M → Estimate fun C h => g.Layer h (A h) C M 1) ∧
  g.UpperExpansion c A

def BoundedLayer (A : ℝ → Field) (B h : ℝ) (u : Field) :=
  g.Solution h u ∧ g.Size (deficit A h u) B

def Localization (c : Cells) (A : ℝ → Field) :=
  (∃ a : ℝ, 0 < a ∧ Small fun h => ∀ u, g.Solution h u → ¬ g.equal u (A h) →
    a ≤ g.supNorm (deficit A h u)) ∧
  ∀ B : ℝ, 0 < B →
    (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
      ∀ u, g.BoundedLayer A B h u → ∀ x ∈ g.closed,
        deficit A h u x ≤ C * Real.exp (-a * g.distCurve x / h)) ∧
    (∀ M : ℕ, 2 ≤ M → Estimate fun C h => ∀ u,
      g.BoundedLayer A B h u → g.Layer h u C M 1) ∧
    ∀ ε : ℝ, 0 < ε → Small fun h => ∀ u, g.BoundedLayer A B h u →
      g.supNorm (deficit A h u) ≤ g.Bmax c + ε

def Far (A : ℝ → Field) (a C h : ℝ) (u : Field) :=
  a ≤ g.supNorm (A h-u) ∧ g.supNorm (A h-u) ≤ C ∧
  (∀ x ∈ g.closed, (∀ y ∈ g.closed, deficit A h u y ≤ deficit A h u x) →
    a ≤ g.distCurve x ∧ u x ≤ g.p x - a) ∧
  h * g.eigenvalue h u 1 ≤ -a ∧
  a*h^3 ≤ ∫ x in {x ∈ g.Ω | a ≤ g.distCurve x}, (A h x - u x)^3

def CloseOrExterior (ε r : ℝ) (u : Field) :=
  g.Size (u-g.m) ε ∨ (∀ x ∈ g.closed, r ≤ g.distCurve x → g.p x ≤ u x)

def Automatic (c : Cells) (A : ℝ → Field) :=
  ∀ B : ℝ, g.Bmax c < B →
    (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => ∀ u, g.Solution h u →
      g.supNorm (deficit A h u) < B ∨ g.Far A a C h u) ∧
    (∃ ε r : ℝ, 0 < ε ∧ r ∈ Ioo 0 g.r₀ ∧
      (Small fun h => ∀ u, g.Solution h u → g.CloseOrExterior ε r u →
        g.supNorm (deficit A h u) < B) ∧
      ∀ M : ℕ, 2 ≤ M → Estimate fun C h => ∀ u, g.Solution h u →
        g.CloseOrExterior ε r u → g.Layer h u C M 1) ∧
    ∀ (h : ℕ → ℝ) (u : ℕ → Field), Tendsto h atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, g.Solution (h n) (u n)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε < h n * g.eigenvalue (h n) (u n) 1) →
      (∀ᶠ n in atTop, g.supNorm (deficit A (h n) (u n)) < B) ∧
      ∀ M : ℕ, 2 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, g.Layer (h n) (u n) C M 1

end Geometry
end Tangential
