module
public import Waves.Converse

/-!
# Stress selection, full spectral density and refined spacing
Sections 11 and 12. All convergence statements are for true solutions. Local
limits use arbitrary moving centers and all further subsequences.
-/

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory _root_.Tangential.Geometry
open scoped Topology ContDiff

def LocalSmooth (V : ℕ → Field) (W : Field) :=
  ContDiff ℝ ∞ W ∧ ∀ k : ℕ, ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
    ∀ x : Pt, mag x ≤ R → ContDiffAt ℝ k (V n) x ∧
      ‖iteratedFDeriv ℝ k (V n - W) x‖ < ε

abbrev Steps := ℕ → ℝ
abbrev Solutions := ℕ → Field

namespace Geometry
variable (g : Geometry) (c : Cells) (A : ℝ → Field)

def Scaled (h : ℝ) (u : Field) (y : ℝ) : Field :=
  let length := h / third (g.κ y)
  fun x => deficit A h u (g.tube (y + length*x.2) (length*x.1)) / twoThirds (g.κ y)

def SequenceBound (B : ℝ) (h : Steps) (u : Solutions) :=
  Tendsto h atTop (𝓝[>] 0) ∧ (∀ᶠ n in atTop, g.BoundedLayer A B (h n) (u n))

def StressLimits (h : Steps) (u : Solutions) (H : Line) :=
  ContDiff ℝ 1 H ∧ Function.Periodic H g.ell ∧ (∀ y, H y ∈ Icc 0 c.HStar) ∧
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : ℝ, ∀ yₙ : ℕ → ℝ, Tendsto yₙ atTop (𝓝 y) →
    let V := fun n => g.Scaled A (h (φ n)) (u (φ n)) (yₙ n)
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W, LocalSmooth (V ∘ ψ) W) ∧
    ∀ W, LocalSmooth V W →
      (∀ z, c.stress W z = H y) ∧
      (H y ∈ Ioo 0 c.HStar → Translate W (c.WH (H y))) ∧
      (H y = c.HStar → W = liftLine c.w₀) ∧
      (H y = 0 → W = 0 ∨ Translate W c.Q)

def limitingI (H : Line) (y : ℝ) := fourThirds (g.κ y) * c.j (H y)
def limitingK (H : Line) (y : ℝ) := third (g.κ y) * c.k (c.j (H y))

/-- Components on the arclength cover. This includes arcs crossing y=0. -/
def ComponentLaw (H : Line) :=
  let I := g.limitingI c H
  (∀ y, 0 < H y →
    let C := connectedComponentIn {z | 0 < H z} y
    (∀ z ∈ C, I z = I y) ∧ C = connectedComponentIn {z | I y < g.J c z} y) ∧
  (∀ y, H y = 0 → I y = g.J c y) ∧
  (∀ y, I y < g.Imax c → ∀ z, I z = I y) ∧
  ((∃ y, H y = c.HStar) → ∀ z, H z = c.HStar)

/-- When one action lies below the global threshold, the sections of the
whole subsequence converge uniformly to the appropriate disk, so the
quantified capture theorem applies eventually. -/
def CaptureCriterion (b : ℝ → Waves) (h : Steps) (u : Solutions) (H : Line) :=
  ∀ y, g.limitingI c H y < g.Imax c →
    ∀ I₁ I₀ : ℝ, g.limitingI c H y < I₁ → I₁ < I₀ → I₀ < g.Imax c →
      (b I₀).p.Capture g A I₀ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (b I₀).p.SectionTube g (h n) I₁ ε (deficit A (h n) (u n))

def indexDensity (H : Line) :=
  (∫ y in (0 : ℝ)..g.ell, g.limitingK c H y) / Real.pi

def CountLimits (h : Steps) (u : Solutions) (H : Line) :=
  ∃ d r : ℕ → ℕ,
    (∀ᶠ n in atTop, g.Index (h n) (u n) (d n) ∧ g.Nullity (h n) (u n) (r n)) ∧
    Tendsto (fun n => h n * d n) atTop (𝓝 (g.indexDensity c H)) ∧
    Tendsto (fun n => h n * r n) atTop (𝓝 0) ∧
    (Tendsto (fun n => h n * d n) atTop (𝓝 0) → ∀ y, H y = 0)

def spacingFloor (H : Line) :=
  -(c.μ / 2) * ∫ y in {y ∈ Ico 0 g.ell | H y = 0}, third (g.κ y)

/-- Eventual inequalities for every ε>0 give the extended-real liminf lower
bound in (12.1), even if the logarithmic sequence is not bounded above. -/
def Spacing (h : Steps) (u : Solutions) (H : Line) :=
  ∀ i : ℕ → ℕ, (∀ n, 1 ≤ i n) →
    Tendsto (fun n => g.eigenvalue (h n) (u n) (i n)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      let l := g.eigenvalue (h n) (u n)
      let gap := l (i n + 2) - l (i n)
      0 < gap ∧ g.spacingFloor c H - ε ≤ h n * Real.log gap

def Selection (b : ℝ → Waves) :=
  ∀ B : ℝ, 0 < B → ∀ h u, g.SequenceBound A B h u →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : Line,
      g.StressLimits c A (h ∘ φ) (u ∘ φ) H ∧ g.ComponentLaw c H ∧
      g.CaptureCriterion c A b (h ∘ φ) (u ∘ φ) H ∧
      g.CountLimits c (h ∘ φ) (u ∘ φ) H ∧ g.Spacing c (h ∘ φ) (u ∘ φ) H

def RefinedSpacing :=
  ∀ B : ℝ, 0 < B → ∀ h u, g.SequenceBound A B h u → ∀ H : Line,
    g.StressLimits c A h u H → g.Spacing c h u H

end Geometry
end Tangential
