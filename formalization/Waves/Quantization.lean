module
public import Waves.Phase

/-!
# Quantized waves and the phase level

The unknowns of the construction are actual approximate and corrected fields.
Energy, the phase mode and its eigenvalue are computed from these fields.
A single family works for every fixed power cutoff, with possibly different
bounds and smallness thresholds for each power.
-/

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory _root_.Tangential.Geometry
open scoped Topology ContDiff

abbrev CircleFamily := ℝ → ℕ → ℝ → ℝ → Field

structure Waves where
  p : Approximation
  trial : CircleFamily
  w : CircleFamily

def phaseDeriv (f : ℝ → Field) (δ : ℝ) : Field := fun x =>
  deriv (fun t => f t x) δ
def phaseJet (f : ℝ → Field) (i : ℕ) (δ : ℝ) : Field := fun x =>
  iteratedDeriv i (fun t => f t x) δ

def H2size (S : Set Pt) (u : Field) :=
  Real.sqrt (sqMass S u + sqMass S (dx u) + sqMass S (dy u) +
    sqMass S (dx (dx u)) + 2*sqMass S (dx (dy u)) + sqMass S (dy (dy u)))

def Maxima (f : Line) (L : ℝ) (n : ℕ) :=
  Exactly {y ∈ Ico 0 L | IsLocalMax f y} n
def Minima (f : Line) (L : ℝ) (n : ℕ) :=
  Exactly {y ∈ Ico 0 L | IsLocalMin f y} n

namespace Waves
variable (b : Waves) (g : Geometry) (c : Cells) (A : ℝ → Field)

def Admitted (I₀ P h : ℝ) (n : ℕ) :=
  1 ≤ n ∧ b.p.Dh g h I₀ ≤ tau*n*h ∧ tau*n*h ≤ b.p.Dh g h (h^P)
def Root (I₀ P h : ℝ) (n : ℕ) (I : ℝ) :=
  1 ≤ n ∧ I ∈ Icc (h^P) I₀ ∧ b.p.Dh g h I = tau*n*h

def Quantization (I₀ P : ℝ) :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
    h^P ≤ I₀ ∧ (∀ I ∈ Icc 0 I₀, deriv (b.p.Dh g h) I ≤ -a) ∧
    ∀ n, (b.Admitted g I₀ P h n ↔ ∃! I : ℝ, b.Root g I₀ P h n I) ∧
      (∀ I, b.Root g I₀ P h n I → b.Admitted g I₀ P h n ∧
        a*I ≤ b.p.d g h n ∧ b.p.d g h n ≤ C*I)

def u (h : ℝ) (n : ℕ) (I δ : ℝ) := recover A h (b.w h n I δ)
def energy (h : ℝ) (n : ℕ) (I δ : ℝ) :=
  let w := b.w h n I δ
  ∫ x in g.Ω, (h^2/2)*(dx w x ^ 2 + dy w x ^ 2) +
    g.Bh A h x * w x ^ 2 - w x ^ 3/3
def Critical (h : ℝ) (n : ℕ) (I δ : ℝ) := deriv (b.energy g A h n I) δ = 0

def theta (h I δ y : ℝ) := b.p.phase h I y + δ
def trialFormula (h I δ : ℝ) (z : Pt) :=
  let s := z.2/h
  b.p.χh h s * b.p.W h (1,z.1,s,polar I (b.theta h I δ z.1))
def psi (h : ℝ) (n : ℕ) (I δ : ℝ) : Field :=
  (Real.sqrt (2*I))⁻¹ • phaseDeriv (b.trial h n I) δ
def e (h : ℝ) (n : ℕ) (I δ : ℝ) : Field :=
  let v := b.psi h n I δ
  (l2Norm g.Ω v)⁻¹ • v
def error (h : ℝ) (n : ℕ) (I δ : ℝ) := b.w h n I δ - b.trial h n I δ
def multiplierB (h : ℝ) (n : ℕ) (I δ : ℝ) :=
  ∫ x in g.Ω, g.residual A h (b.w h n I δ) x * b.e g h n I δ x

def Circle (h : ℝ) (n : ℕ) (I : ℝ) :=
  let E := b.energy g A h n I
  ContDiff ℝ ∞ E ∧ Function.Periodic E tau ∧
  (∀ f ∈ ({b.w h n I, b.trial h n I} : Set (ℝ → Field)),
    ContDiffOn ℝ ∞ (fun z : ℝ × Pt => f z.1 z.2) (univ ×ˢ g.closed) ∧
    ∀ δ : ℝ, g.equal (f (δ+tau)) (f δ) ∧ Neumann g.Ω (f δ)) ∧
  ∀ δ : ℝ,
    let w := b.w h n I δ
    let e := b.e g h n I δ
    let B := b.multiplierB g A h n I δ
    let tangent := phaseDeriv (b.w h n I) δ
    let factor := ∫ x in g.Ω, e x * tangent x
    g.CutLift (b.trial h n I δ) (b.trialFormula h I δ) ∧
    0 < l2Norm g.Ω (b.psi h n I δ) ∧
    EqOn (g.residual A h w) (B • e) g.Ω ∧
    (∫ x in g.Ω, b.error h n I δ x * e x) = 0 ∧
    0 < factor ∧ deriv E δ = B * factor ∧
    (b.Critical g A h n I δ ↔ g.Solution h (b.u A h n I δ))

def Complement (I₀ P : ℝ) :=
  (Small fun h => ∀ n I, b.Root g I₀ P h n I → b.Circle g A h n I) ∧
  ∀ i : ℕ, Flat fun e h => ∀ n I, b.Root g I₀ P h n I → ∀ δ : ℝ,
    H2size g.Ω (phaseJet (b.error h n I) i δ) +
      |iteratedDeriv i (b.multiplierB g A h n I) δ| ≤ e

def correction (h : ℝ) (n : ℕ) (I δ : ℝ) (z : Pt) :=
  let S := g.S h z.1 z.2
  (b.w h n I δ - b.p.ref h) (g.tube z.1 z.2) - twoThirds (g.κ z.1) *
    (c.F (g.jy z.1 I) (S,b.theta h I δ z.1) - c.w₀ S)

/-- Uniform estimates. The constants precede the winding, flux, phase and point. -/
def WaveEstimates (I₀ P : ℝ) :=
  (Estimate fun C h => ∀ n I, b.Root g I₀ P h n I →
    ∀ δ, b.Critical g A h n I δ → ∀ y r : ℝ, |r| < g.r₀ →
      |b.correction g c h n I δ (y,r)| ≤ C*h*Real.sqrt I) ∧
  (∀ R : ℝ, 0 < R → ∀ i j : ℕ, Estimate fun C h => ∀ n I, b.Root g I₀ P h n I →
    ∀ δ, b.Critical g A h n I δ → ∀ y r : ℝ, |r| ≤ R*h →
      h^(i+j) * |mixed (b.correction g c h n I δ) i j (y,r)| ≤ C*h*Real.sqrt I) ∧
  ∀ M : ℕ, 2 ≤ M → Estimate fun C h => ∀ n I, b.Root g I₀ P h n I →
    ∀ δ, b.Critical g A h n I δ → g.Layer h (b.u A h n I δ) C M 1

def phaseLevel (h : ℝ) (n : ℕ) (I δ : ℝ) :=
  g.eigenvalue h (b.u A h n I δ) (2*n)
def width (a h I : ℝ) := a * |deriv (b.p.Dh g h) I| * min I (h^2/I)

def PhaseWindow (a h : ℝ) (n : ℕ) (I δ : ℝ) :=
  let u := b.u A h n I δ
  let l := b.phaseLevel g A h n I δ
  let γ := b.width g a h I
  let H := iteratedDeriv 2 (b.energy g A h n I) δ
  0 < γ ∧ g.Spectrum h u ∧ Count ℝ (g.BelowLevel h u (-γ)) (2*n-1) ∧
  l ∈ Icc (-γ) γ ∧ Count ℝ (g.Mode h u l) 1 ∧
  (∀ i : ℕ, 1 ≤ i → g.eigenvalue h u i ∈ Icc (-γ) γ → i = 2*n) ∧
  Real.sign l = Real.sign H ∧
  (l < 0 → g.Index h u (2*n) ∧ g.Nullity h u 0) ∧
  (0 < l → g.Index h u (2*n-1) ∧ g.Nullity h u 0) ∧
  (l = 0 → g.Index h u (2*n-1) ∧ g.Nullity h u 1 ∧
    ∀ v, g.Mode h u 0 v → ∃ b₀ : ℝ,
      g.equal v (b₀ • phaseDeriv (b.w h n I) δ))

def OppositePhases (h : ℝ) (n : ℕ) (I : ℝ) :=
  ∃ δ₁ δ₂ : ℝ, b.Critical g A h n I δ₁ ∧ b.Critical g A h n I δ₂ ∧
    g.Solution h (b.u A h n I δ₁) ∧ g.Solution h (b.u A h n I δ₂) ∧
    ¬ g.equal (b.u A h n I δ₁) (b.u A h n I δ₂) ∧
    0 ≤ b.phaseLevel g A h n I δ₁ ∧ b.phaseLevel g A h n I δ₂ ≤ 0

def ExactWaves (I₀ P : ℝ) :=
  (∃ a : ℝ, 0 < a ∧ Small fun h => ∀ n I, b.Root g I₀ P h n I →
    b.OppositePhases g A h n I ∧
    ∀ δ, b.Critical g A h n I δ →
      g.Solution h (b.u A h n I δ) ∧ g.DeficitSolution A h (b.w h n I δ) ∧
      Maxima (g.trace (b.w h n I δ - b.p.ref h)) g.ell n ∧
      Minima (g.trace (b.w h n I δ - b.p.ref h)) g.ell n ∧
      b.PhaseWindow g A a h n I δ ∧
      ∀ n' I' δ', b.Root g I₀ P h n' I' → b.Critical g A h n' I' δ' →
        (g.equal (b.u A h n I δ) (b.u A h n' I' δ') ↔
          n = n' ∧ I = I' ∧ SameAngle tau δ δ')) ∧
  Flat fun e h => ∀ n I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ →
    |b.phaseLevel g A h n I δ| ≤ e

def Curve (I₀ : ℝ) :=
  ∀ P : ℝ, 0 < P → b.Quantization g I₀ P ∧ b.Complement g A I₀ P ∧
    b.WaveEstimates g c A I₀ P ∧ b.ExactWaves g A I₀ P

def windings (h d₁ d₂ : ℝ) :=
  {n : ℕ | 1 ≤ n ∧ b.p.d g h n ∈ Icc d₁ d₂}

/-- Consequences for sufficiently small fixed detuning bands, p. 3. -/
def FixedBand (I₀ : ℝ) :=
  ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ < d₂ → d₂ < d₀ →
  ∀ P : ℝ, 0 < P →
    (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
      let N := b.windings g h d₁ d₂
      N.Finite ∧ |(N.ncard : ℝ) - (d₂-d₁)/(tau*h)| ≤ C ∧
      ∀ n ∈ N, b.Admitted g I₀ P h n ∧
        ∀ I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ →
          let u := b.u A h n I δ
          (∀ y, u (g.γ y) < g.p (g.γ y)) ∧ Maxima (g.trace (b.w h n I δ)) g.ell n ∧
          (∃ y, a ≤ |deriv (g.trace (u-g.m)) y|) ∧
          ∃ i, g.Index h u i ∧ |(i : ℝ) - 2*n| ≤ C ∧
            |g.D c / (Real.pi*h) - i - b.p.d g h n / (Real.pi*h)| ≤ C) ∧
    ∀ B : ℝ, 0 < B → ∀ M : ℕ, 2 ≤ M → ∀ θ ∈ Ico (0 : ℝ) 1,
      Small fun h => ∀ n ∈ b.windings g h d₁ d₂, ∀ I, b.Root g I₀ P h n I →
        ∀ δ, b.Critical g A h n I δ → ¬ g.Layer h (b.u A h n I δ) B M θ

end Waves
end Tangential
