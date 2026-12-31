module
public import Waves.Domain
public import Waves.Twists

/-!
# Nonlinear flux and phase on a closed interface, Sections 8 and 9

For the all-orders construction the coordinate tuples are (ρ,y,I) and
(ρ,y,s,Z). Here Z is Cartesian, I = |Z|²/2. The polar evaluation of the
averaged flux is extended smoothly through zero before taking derivatives.
-/

@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped Topology ContDiff

abbrev KPoint := ℝ × ℝ × ℝ
abbrev WPoint := ℝ × ℝ × ℝ × Pt
abbrev Speed := KPoint → ℝ
abbrev Profile := WPoint → ℝ

def action (Z : Pt) := dot2 Z Z / 2
def rot (Z : Pt) : Pt := (-Z.2,Z.1)
def polar (I α : ℝ) : Pt := Real.sqrt (2*I) • (Real.cos α, Real.sin α)
def kRange (I₀ : ℝ) : Set KPoint := {p | p.1 ∈ Icc 0 1 ∧ p.2.2 ∈ Icc 0 I₀}
def wRange (I₀ : ℝ) : Set WPoint := {p | p.1 ∈ Icc 0 1 ∧ action p.2.2.2 ≤ I₀}
def Cutoff (f : Line) (r R : ℝ) :=
  ContDiff ℝ ∞ f ∧ (∀ x : ℝ, |x| ≤ r → f x = 1) ∧ tsupport f ⊆ Ioo (-R) R

def sDer (W : Profile) (p : WPoint) :=
  deriv (fun s => W (p.1,p.2.1,s,p.2.2.2)) p.2.2.1
def angular (W : Profile) (p : WPoint) := fderiv ℝ W p (0,0,0,rot p.2.2.2)
def drift (h : ℝ) (K : Speed) (W : Profile) (p : WPoint) :=
  let Z := p.2.2.2
  fderiv ℝ W p (0,h,0,K (p.1,p.2.1,action Z) • rot Z)

structure Approximation where
  ξ₀ : Line
  χ : Line
  K : ℝ → Speed
  W : ℝ → Profile
  ref : ℝ → Field

namespace Geometry
variable (g : Geometry)
def J (c : Cells) (y : ℝ) := c.jMax * fourThirds (g.κ y)
def Imax (c : Cells) := sInf (range (g.J c))
def slopePath (ρ y : ℝ) :=
  ((1-ρ) * (∫ v in (0 : ℝ)..g.ell, third (g.κ v)) / g.ell + ρ * third (g.κ y)) ^ 3
def jy (y I : ℝ) := I / fourThirds (g.κ y)
def K₀ (c : Cells) (y I : ℝ) := third (g.κ y) * c.k (g.jy y I)
def Kpath (c : Cells) (p : KPoint) :=
  let κ := g.slopePath p.1 p.2.1
  third κ * c.k (p.2.2 / fourThirds κ)
def Wpath (c : Cells) (ρ y s α I : ℝ) :=
  let κ := g.slopePath ρ y
  twoThirds κ * c.F (I / fourThirds κ) (third κ * s,α)
def φpath (c : Cells) (ρ y s : ℝ) :=
  let κ := g.slopePath ρ y
  κ ^ (1/6 : ℝ) * c.φ (third κ * s)
def D₀ (c : Cells) (I : ℝ) := ∫ y in (0 : ℝ)..g.ell, g.K₀ c y I
def D (c : Cells) := c.kStar * ∫ y in (0 : ℝ)..g.ell, third (g.κ y)
def S (h y r : ℝ) := third (g.κ y) * r/h

/-- Coordinates are evaluated only in the tube. The continuation is zero
everywhere else in the closed physical domain. -/
def CutLift (w f : Field) :=
  (∀ y r : ℝ, |r| < g.r₀ → w (g.tube y r) = f (y,r)) ∧
  ∀ x ∈ g.closed, g.r₀ ≤ g.distCurve x → w x = 0
end Geometry

namespace Approximation
variable (p : Approximation)
def speed (h ρ y I : ℝ) := p.K h (ρ,y,I)
def freq (h y I : ℝ) := p.speed h 1 y I
def Dpath (g : Geometry) (h ρ I : ℝ) :=
  ∫ y in (0 : ℝ)..g.ell, p.speed h ρ y I
def Dh (g : Geometry) (h I : ℝ) := p.Dpath g h 1 I
def tPath (h ρ I y : ℝ) := (∫ v in (0 : ℝ)..y, p.speed h ρ v I)/h
def phase (h I y : ℝ) := p.tPath h 1 I y
def d (g : Geometry) (h : ℝ) (n : ℕ) := p.Dh g h 0 - tau*n*h
def χh (h s : ℝ) := p.χ (Real.sqrt h * s)

def metric (g : Geometry) (h : ℝ) (x : WPoint) :=
  let s := x.2.2.1
  1 + x.1 * g.curvature x.2.1 * h * s * p.ξ₀ (Real.sqrt h * s)
def extendedB (g : Geometry) (c : Cells) (A : ℝ → Field) (h : ℝ) (x : WPoint) :=
  let y := x.2.1
  let s := x.2.2.1
  let κ := g.slopePath x.1 y
  twoThirds κ * c.upper (third κ * s) + x.1 * p.ξ₀ (Real.sqrt h * s) *
    (g.Bh A h (g.tube y (h*s)) - g.B₀ c.upper y s)
def momentum (g : Geometry) (h : ℝ) (x : WPoint) :=
  drift h (p.K h) (p.W h) x / p.metric g h x
def R (g : Geometry) (c : Cells) (A : ℝ → Field) (h : ℝ) (x : WPoint) :=
  let a := p.metric g h
  let W := p.W h
  (-sDer (fun u => a u * sDer W u) x / a x -
    drift h (p.K h) (p.momentum g h) x / a x +
    2*p.extendedB g c A h x * W x - W x ^ 2)
def flux (g : Geometry) (h : ℝ) (x : KPoint) :=
  (∫ u in slab tau,
    let z : WPoint := (x.1,x.2.1,u.1,polar x.2.2 u.2)
    p.momentum g h z * angular (p.W h) z) / tau

def SmoothFamily (I₀ : ℝ) (g : Geometry) :=
  Cutoff p.ξ₀ 1 2 ∧ Cutoff p.χ (1/3) (1/2) ∧
  Small fun h =>
    2 * Real.sqrt h < g.r₀ ∧
    (∀ x ∈ kRange I₀, ContDiffAt ℝ ∞ (fun u : ℝ × KPoint => p.K u.1 u.2) (h,x) ∧
      p.K h (x.1,x.2.1+g.ell,x.2.2) = p.K h x) ∧
    (∀ x ∈ wRange I₀, ContDiffAt ℝ ∞ (fun u : ℝ × WPoint => p.W u.1 u.2) (h,x) ∧
      p.W h (x.1,x.2.1+g.ell,x.2.2) = p.W h x ∧ 0 < p.metric g h x)

/-- Profiles and residuals use derivatives of every order, with arbitrary
fixed exponential weight. The y and ρ coordinates are among the variables. -/
def Expansions (g : Geometry) (c : Cells) (I₀ : ℝ) :=
  ∃ (K : ℕ → Speed) (W : ℕ → Profile),
    (∀ x ∈ kRange I₀, K 0 x = g.Kpath c x) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y s α : ℝ, ∀ I ∈ Icc 0 I₀,
      W 0 (ρ,y,s,polar I α) = g.Wpath c ρ y s α I) ∧
    (∀ i : ℕ, (∀ x ∈ kRange I₀, ContDiffAt ℝ ∞ (K i) x) ∧
      (∀ x ∈ wRange I₀, ContDiffAt ℝ ∞ (W i) x) ∧
      (∀ b : ℝ, 0 < b → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ wRange I₀,
        Real.exp (b*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (W i) x‖ ≤ C)) ∧
    (∀ n m : ℕ, Estimate fun C h => ∀ x ∈ kRange I₀,
      ‖iteratedFDeriv ℝ m (fun z => p.K h z -
        ∑ i ∈ Finset.range (n+1), h^i * K i z) x‖ ≤ C*h^(n+1)) ∧
    (∀ n m : ℕ, ∀ b : ℝ, 0 < b → Estimate fun C h => ∀ x ∈ wRange I₀,
      Real.exp (b*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (fun z => p.W h z -
        ∑ i ∈ Finset.range (n+1), h^i * W i z) x‖ ≤ C*h^(n+1)) ∧
    (Small fun h =>
      (∀ y : ℝ, ∀ I ∈ Icc 0 I₀, p.speed h 0 y I = K 0 (0,y,I)) ∧
      ∀ y s : ℝ, ∀ Z : Pt, action Z ≤ I₀ → p.W h (0,y,s,Z) = W 0 (0,y,s,Z)) ∧
    (∀ m : ℕ, Estimate fun C h => ∀ x ∈ kRange I₀,
      ‖iteratedFDeriv ℝ m (fun z => deriv (fun t => p.K t z) h) x‖ ≤ C) ∧
    (∀ i : ℕ, 1 ≤ i → ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ I ∈ Icc 0 I₀,
      (∫ x in slab tau, W i (ρ,y,x.1,polar I x.2) *
        g.φpath c ρ y x.1 * Real.sin x.2) = 0)

def ApproximatePDE (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) :=
  (∀ m : ℕ, ∀ b : ℝ, 0 < b → Flat fun e h => ∀ x ∈ wRange I₀,
    Real.exp (b*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (p.R g c A h) x‖ ≤ e) ∧
  ∃ Jext : ℝ → Speed,
    (Small fun h => ∀ x ∈ kRange I₀, ContDiffAt ℝ ∞ (Jext h) x ∧
      Jext h x = p.flux g h x) ∧
    ∀ m : ℕ, Flat fun e h => ∀ x ∈ kRange I₀,
      ‖iteratedFDeriv ℝ m (fun z : KPoint => Jext h z - z.2.2) x‖ ≤ e

def Reference (g : Geometry) (c : Cells) (A : ℝ → Field) :=
  (Small fun h => ContDiffOn ℝ ∞ (p.ref h) g.closed ∧ Neumann g.Ω (p.ref h) ∧
    g.CutLift (p.ref h) (fun x =>
      p.χh h (x.2/h) * p.W h (1,x.1,x.2/h,0))) ∧
  (Flat fun e h => Uniform g.Ω (g.residual A h (p.ref h)) e) ∧
  Estimate fun C h => ∀ y r : ℝ, |r| < g.r₀ →
    |p.ref h (g.tube y r) - twoThirds (g.κ y) * c.w₀ (g.S h y r)| ≤ C*h

def FrequencyControl (g : Geometry) (c : Cells) (I₀ : ℝ) :=
  (∀ m : ℕ, Estimate fun C h => ∀ y : ℝ, ∀ I ∈ Icc 0 I₀,
    ‖iteratedFDeriv ℝ m (fun z : Pt => p.freq h z.1 z.2 - g.K₀ c z.1 z.2) (y,I)‖ ≤ C*h) ∧
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
    ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ I ∈ Icc 0 I₀,
      deriv (p.Dpath g h ρ) I ∈ Icc (-C*g.ell) (-a*g.ell) ∧
      ∀ y : ℝ, p.speed h ρ y I ∈ Icc a C ∧ deriv (p.speed h ρ y) I ∈ Icc (-C) (-a)

def Realization (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) :=
  p.SmoothFamily I₀ g ∧ p.Expansions g c I₀ ∧ p.ApproximatePDE g c A I₀ ∧
  p.Reference g c A ∧ p.FrequencyControl g c I₀

end Approximation
end Tangential
