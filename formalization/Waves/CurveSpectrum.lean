module
public import Waves.Quantization

/-! # Frequency endpoint and transfer of the phase gap (Section 9)
Compression is restriction of the closed form to the mass-orthogonal space.
The strict count below the negative edge and the upper count including the
positive edge exclude eigenvalues at either endpoint of the closed gap.
-/

@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set _root_.Tangential.Geometry
open scoped Topology ContDiff

namespace Geometry
variable (g : Geometry) (c : Cells)
def Dstar := g.D₀ c (g.Imax c)
def Endpoint :=
  0 < g.Imax c ∧ g.D₀ c 0 = g.D c ∧
  (0 < g.Dstar c ↔ ∃ s t, g.κ s ≠ g.κ t) ∧
  (∀ I ∈ Ico 0 (g.Imax c), deriv (g.D₀ c) I =
    ∫ y in (0 : ℝ)..g.ell, deriv c.k (g.jy y I) / g.κ y) ∧
  Tendsto (g.D₀ c) (𝓝[<] (g.Imax c)) (𝓝 (g.Dstar c)) ∧
  Tendsto (deriv (g.D₀ c)) (𝓝[<] (g.Imax c)) atBot ∧
  ((∀ y, g.J c y = g.Imax c → 0 < iteratedDeriv 2 (g.J c) y) →
    ∃ Y : Finset ℝ, (∀ y, y ∈ Y ↔ y ∈ Ico 0 g.ell ∧ g.J c y = g.Imax c) ∧
      let C := 2*Real.pi^2*c.μ * ∑ y ∈ Y,
        third (g.κ y) / Real.sqrt (iteratedDeriv 2 (g.J c) y / 2)
      let d := fun I => g.Imax c - I
      0 < C ∧ EquivalentAt (deriv (g.D₀ c))
        (fun I => -C / (Real.sqrt (d I) * Real.log (1/d I)^2)) (𝓝[<] (g.Imax c)) ∧
      EquivalentAt (fun I => g.D₀ c I - g.Dstar c)
        (fun I => 2*C*Real.sqrt (d I) / Real.log (1/d I)^2) (𝓝[<] (g.Imax c)))

def LowerCorrection (F : Field) :=
  ContDiff ℝ ∞ F ∧ (∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y s,
    |F (y,s)| ≤ C * (1+|s|)^N) ∧
  ∀ y s,
    -dy (dy F) (y,s) + 2*g.B₀ c.lower y s*F (y,s) =
      g.curvature y * deriv (g.B₀ c.lower y) s +
      g.κ y * dy (dy (g.pull g.q)) (y,0) * s^3 + lap g.p (g.γ y)

def FirstShift (p : Approximation) :=
  ∃ F : Field, g.LowerCorrection c F ∧ (∀ f, g.LowerCorrection c f → f = F) ∧
    let shift₁ := ∫ y in (0 : ℝ)..g.ell,
      (∫ s : ℝ, F (y,s)*g.φpath c 1 y s ^ 2) / (c.kStar*third (g.κ y))
    Estimate fun C h => |p.Dh g h 0 - g.D c + h*shift₁| ≤ C*h^2

/-- Frozen linearized equation in the physical s,τ units, including I=0. -/
def FrozenKernel :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ I ∈ Ico 0 (g.Imax c), ∀ α : ℝ, ∀ v : Field,
    let κ := g.slopePath ρ y
    let K := g.Kpath c (ρ,y,I)
    let W := fun x : Pt => g.Wpath c ρ y x.1 (K*x.2+α) I
    (BoundedField v ∧ ContDiff ℝ 2 v ∧
      ∀ x, -lap v x + 2*(twoThirds κ * c.upper (third κ * x.1) - W x)*v x = 0) ↔
      (if 0 < I then ∃ a : ℝ, ∀ x, v x =
        a * deriv (fun θ => g.Wpath c ρ y x.1 θ I) (K*x.2+α)
       else ∃ a b : ℝ, ∀ x, v x = g.φpath c ρ y x.1 *
          (a * Real.cos (K*x.2) + b * Real.sin (K*x.2)))
end Geometry

def gapScale (h I : ℝ) := I / (1 + I/h)^2

def CompressionGap (D : Jet → Prop) (m q : Jet → ℝ) (ortho : Jet → Prop)
    (n : ℕ) (γ : ℝ) :=
  let D' := fun v => D v ∧ ortho v
  Count ℝ (Below D' m q (-γ)) (2*n-1) ∧
    ¬ Directions ℝ (fun v => D' v ∧ 0 < m v ∧ q v ≤ γ*m v) (2*n)

def UnrestrictedGap (D : Jet → Prop) (m q : Jet → ℝ) (mode : ℝ → Field → Prop)
    (n : ℕ) (γ e : ℝ) :=
  let l := level D m q
  Ordered D m q mode l ∧ Count ℝ (Below D m q (-γ)) (2*n-1) ∧
    |l (2*n)| ≤ e ∧ |l (2*n)| ≤ γ ∧ Count ℝ (mode (l (2*n))) 1 ∧
    ∀ i : ℕ, 1 ≤ i → |l i| ≤ γ → i = 2*n

namespace Approximation
variable (p : Approximation) (g : Geometry) (c : Cells) (A : ℝ → Field)

def Along (I₀ P h ρ : ℝ) (n : ℕ) (I : ℝ) :=
  1 ≤ n ∧ I ∈ Icc (h^P) I₀ ∧ p.Dpath g h ρ I = tau*n*h

/-- Here x=(s,τ). The physical arclength is hτ. -/
def longPoint (h ρ I δ : ℝ) (x : Pt) : WPoint :=
  (ρ,h*x.2,x.1,polar I (p.tPath h ρ I (h*x.2) + δ))
def longMetric (h ρ : ℝ) : Field := fun x => p.metric g h (ρ,h*x.2,x.1,0)
def longPotential (h ρ I δ : ℝ) : Field := fun x =>
  let z := p.longPoint h ρ I δ x
  2 * (p.extendedB g c A h z - p.W h z)
def longPsi (h ρ I δ : ℝ) : Field := fun x =>
  angular (p.W h) (p.longPoint h ρ I δ x) / Real.sqrt (2*I)
def longMass (h ρ : ℝ) (v : Jet) :=
  ∫ x in slab (g.ell/h), p.longMetric g h ρ x * v.1 x ^ 2
def longQ (h ρ I δ : ℝ) (v : Jet) :=
  let a := p.longMetric g h ρ
  let V := p.longPotential g c A h ρ I δ
  ∫ x in slab (g.ell/h), a x * (v.2.1 x ^ 2 + v.2.2 x ^ 2 / a x ^ 2 + V x * v.1 x ^ 2)
def longMode (h ρ I δ l : ℝ) (v : Field) :=
  let a := p.longMetric g h ρ
  let V := p.longPotential g c A h ρ I δ
  v ≠ 0 ∧ Period v (g.ell/h) ∧ ContDiff ℝ 2 v ∧ MemLp v 2 (volume.restrict (slab (g.ell/h))) ∧
  ∀ x, -dx (a * dx v) x / a x - dy (dy v / a) x / a x + V x * v x = l * v x

def CylinderGap (I₀ P : ℝ) :=
  ∃ a : ℝ, 0 < a ∧ Flat fun e h =>
    ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n I, p.Along g I₀ P h ρ n I → ∀ δ : ℝ,
      let D := CellForm (some (g.ell/h))
      let m := p.longMass g h ρ
      let q := p.longQ g c A h ρ I δ
      let ψ := p.longPsi h ρ I δ
      let orth := fun v : Jet =>
        (∫ x in slab (g.ell/h), p.longMetric g h ρ x * v.1 x * ψ x) = 0
      let γ := a * gapScale h I
      0 < sqMass (slab (g.ell/h)) ψ ∧ CompressionGap D m q orth n γ ∧
      UnrestrictedGap D m q (p.longMode g c A h ρ I δ) n γ e
end Approximation

namespace Waves
variable (b : Waves) (g : Geometry) (A : ℝ → Field)
def TransferGap (I₀ P : ℝ) :=
  ∃ a : ℝ, 0 < a ∧ Flat fun e h =>
    ∀ n I, b.Root g I₀ P h n I → ∀ δ : ℝ,
      let u := recover A h (b.trial h n I δ)
      let ψ := b.psi h n I δ
      let orth := fun v : Jet => (∫ x in g.Ω, v.1 x * ψ x) = 0
      let γ := a * gapScale h I
      0 < sqMass g.Ω ψ ∧ CompressionGap (HOne g.Ω) g.mass (g.Q h u) orth n γ ∧
      UnrestrictedGap (HOne g.Ω) g.mass (g.Q h u) (g.Mode h u) n γ e
end Waves
end Tangential
