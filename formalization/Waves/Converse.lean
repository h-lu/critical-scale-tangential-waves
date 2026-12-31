module
public import Waves.Quantization

/-! # Two section coordinates, Proposition 10.1 and Theorem 10.2
The projection is specified by the symplectic pairings with both columns
of the constructed section. The section hypothesis does not require a
global phase, a nonzero flux, or closeness to a previously exact solution.
-/

@[expose] public noncomputable section
namespace Tangential
open Filter Set MeasureTheory _root_.Tangential.Geometry
open scoped Topology ContDiff

abbrev Pair := Line × Line
abbrev Coordinates := ℝ → Field → ℝ → Pt
def squarePair (X : Pair) := MemLp X.1 2 ∧ MemLp X.2 2
def sectionNorm (X : Pair) := Real.sqrt (∫ s, X.1 s ^ 2 + X.2 s ^ 2)
def sectionDistance (X Y : Pair) := sectionNorm (X-Y)
def omega (X Y : Pair) := ∫ s, X.1 s * Y.2 s - X.2 s * Y.1 s

namespace Approximation
variable (p : Approximation) (g : Geometry)
def u₁ (h : ℝ) (w : Field) (t s : ℝ) := p.χh h s * w (g.tube (h*t) (h*s))

def X (h : ℝ) (w : Field) (t : ℝ) : Pair :=
  (p.u₁ g h w t, fun s => deriv (fun z => p.u₁ g h w z s) t / p.metric g h (1,h*t,s,0))

def sectionAt (h ρ y : ℝ) (Z : Pt) : Pair :=
  (fun s => p.W h (ρ,y,s,Z), fun s => p.momentum g h (ρ,y,s,Z))
def column (h ρ y : ℝ) (Z v : Pt) : Pair :=
  (fun s => deriv (fun t : ℝ => (p.sectionAt g h ρ y (Z+t • v)).1 s) 0,
   fun s => deriv (fun t : ℝ => (p.sectionAt g h ρ y (Z+t • v)).2 s) 0)

def SectionIdentity (I₀ : ℝ) :=
  Flat fun e h => ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ Z : Pt, action Z ≤ I₀ →
    let E := p.column g h ρ y Z
    squarePair (E (1,0)) ∧ squarePair (E (0,1)) ∧
    |omega (E (1,0)) (E (0,1)) + 1| ≤ e

def SectionTube (h I₁ ε : ℝ) (w : Field) :=
  ∀ t : ℝ, ∃ Z : Pt, action Z ≤ I₁ ∧
    squarePair (p.X g h w t) ∧ squarePair (p.sectionAt g h 1 (h*t) Z) ∧
    sectionDistance (p.X g h w t) (p.sectionAt g h 1 (h*t) Z) ≤ ε

def Orthogonal (h I₀ r : ℝ) (w : Field) (t : ℝ) (Z : Pt) :=
  let R := p.X g h w t - p.sectionAt g h 1 (h*t) Z
  let E := p.column g h 1 (h*t) Z
  action Z < I₀ ∧ squarePair R ∧ sectionNorm R < r ∧
  omega (E (1,0)) R = 0 ∧ omega (E (0,1)) R = 0

def Projected (h I₀ r : ℝ) (w : Field) (Z : ℝ → Pt) :=
  ContDiff ℝ ∞ Z ∧ Function.Periodic Z (g.ell/h) ∧
  ∀ t, p.Orthogonal g h I₀ r w t (Z t) ∧
    ∀ z, p.Orthogonal g h I₀ r w t z → z = Z t

def DriftBound (h e : ℝ) (w : Field) (Z : ℝ → Pt) :=
  ∀ t : ℝ,
    mag (deriv Z t - p.freq h (h*t) (action (Z t)) • rot (Z t)) ≤ e ∧
    ∀ s : ℝ, |p.u₁ g h w t s - p.W h (1,h*t,s,Z t)| ≤ e

def DistanceToRef (A : ℝ → Field) (h : ℝ) (u : Field) :=
  g.supNorm (deficit A h u - p.ref h)
def CloseSection (A : ℝ → Field) (I₁ B ε η h : ℝ) (u : Field) :=
  (g.BoundedLayer A B h u ∧ p.SectionTube g h I₁ ε (deficit A h u)) ∨
  (g.Solution h u ∧ p.DistanceToRef g A h u ≤ η)
def Captured (A : ℝ → Field) (I₀ I₁ B ε η r : ℝ) (Z : Coordinates) :=
  (Small fun h => ∀ u, p.CloseSection g A I₁ B ε η h u →
    p.Projected g h I₀ r (deficit A h u) (Z h u)) ∧
  Flat fun e h => ∀ u, p.CloseSection g A I₁ B ε η h u →
    p.DriftBound g h e (deficit A h u) (Z h u)

def Capture (A : ℝ → Field) (I₀ : ℝ) :=
  ∀ I₁ ∈ Ioo 0 I₀, ∀ B : ℝ, 0 < B →
    ∃ ε η r : ℝ, 0 < ε ∧ 0 < η ∧ 0 < r ∧
    ∃ Z : Coordinates, p.Captured g A I₀ I₁ B ε η r Z
end Approximation

namespace Waves
variable (b : Waves) (g : Geometry) (A : ℝ → Field)

def Represents (I₀ P h : ℝ) (u : Field) (n : ℕ) (I δ : ℝ) :=
  b.Root g I₀ P h n I ∧ b.Critical g A h n I δ ∧ g.equal u (b.u A h n I δ)

def Recovered (I₀ P h : ℝ) (u : Field) (n : ℕ) (I δ : ℝ) :=
  b.Represents g A I₀ P h u n I δ ∧
    ∀ n' I' δ', b.Represents g A I₀ P h u n' I' δ' →
      n' = n ∧ I' = I ∧ SameAngle tau δ' δ

def Converse (I₀ : ℝ) :=
  (∀ I₁ ∈ Ioo 0 I₀, ∀ B : ℝ, 0 < B →
    ∃ ε η r : ℝ, 0 < ε ∧ 0 < η ∧ 0 < r ∧
    ∃ Z : Coordinates, b.p.Captured g A I₀ I₁ B ε η r Z ∧
      ∀ p : ℝ, 0 < p → Flat fun e h => ∀ u, b.p.CloseSection g A I₁ B ε η h u →
        h^p ≤ action (Z h u 0) → ∃ n I δ,
          b.Recovered g A I₀ (p+1) h u n I δ ∧ |I - action (Z h u 0)| ≤ e) ∧
  (∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧
    ∀ μ : ℝ, 0 < μ → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
      ∀ u, g.Solution h u →
        let d := b.p.DistanceToRef g A h u
        d ∈ Icc (h^μ) ε → ∃ n I δ,
          b.Recovered g A I₀ (2*μ+2) h u n I δ ∧ I < r ∧
          a*d^2 ≤ b.p.d g h n ∧ b.p.d g h n ≤ C*d^2)

end Waves
end Tangential
