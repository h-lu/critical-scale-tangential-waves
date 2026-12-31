module
public import Waves.Domain

/-! # The Gaussian trace in Theorem 1.3
The trace and its scaled tangential derivative are evaluated on the arclength
cover. We count representatives in the half-open fundamental interval. -/

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

def GaussianCutoff (ξ : Line) :=
  ContDiff ℝ ∞ ξ ∧ (∀ x, 0 ≤ ξ x) ∧ tsupport ξ ⊆ Ioo (-2) 2 ∧
  (∀ᶠ x in 𝓝 (0 : ℝ), ξ x = 1)

namespace Geometry
variable (g : Geometry)

def b (c : Cells) (y : ℝ) := Real.sqrt c.v₀ * third (g.κ y)

def G (c : Cells) (ξ : Line) (h : ℝ) (v : Field) (y : ℝ) :=
  ∫ s : ℝ, ξ (Real.sqrt h * s) * Real.exp (-3 * (g.b c y)^2 * s^2 / 5) *
    v (g.tube y (h*s))

def dataPair (c : Cells) (ξ : Line) (h : ℝ) (v : Field) (y : ℝ) : Pt :=
  (g.G c ξ h v y, h * deriv (g.G c ξ h v) y)

def TraceCount (c : Cells) (ξ : Line) (h : ℝ) (i : ℕ) (v : Field) :=
  let f := g.G c ξ h v
  Function.Periodic f g.ell ∧ ContDiff ℝ 1 f ∧
  (∀ y, g.dataPair c ξ h v y ≠ 0 ∧ (f y = 0 → deriv f y ≠ 0)) ∧
  Exactly {y ∈ Ico 0 g.ell | f y = 0} (2 * (i / 2))

def Window (c : Cells) (A : ℝ → Field) (ξ : Line) (δ C h : ℝ) (u : Field) :=
  let l := g.eigenvalue h u
  g.Spectrum h u ∧
  (∀ i : ℕ, 1 ≤ i → |l i| ≤ δ →
    (∀ v, g.Mode h u (l i) v → g.TraceCount c ξ h i v) ∧
    ¬ Directions ℝ (g.Mode h u (l i)) 3 ∧
    Real.exp (-C/h) ≤ l (i+2) - l i) ∧
  (¬ g.equal u (A h) → ∃ i : ℕ, 1 ≤ i ∧ |l i| ≤ δ)

def TwoSolutionBound (c : Cells) (A : ℝ → Field) (ξ : Line) (B C h : ℝ) :=
  ∀ u v, g.BoundedLayer A B h u → g.BoundedLayer A B h v →
    let w := deficit A h u - deficit A h v
    ∀ y : ℝ, l2Norm g.Ω w ≤ Real.exp (C/h) * mag (g.dataPair c ξ h w y)

def Oscillation (c : Cells) (A : ℝ → Field) :=
  ∀ ξ : Line, GaussianCutoff ξ → ∀ B : ℝ, 0 < B →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Small fun h =>
      2 * Real.sqrt h < g.r₀ ∧
      (∀ u, g.BoundedLayer A B h u → g.Window c A ξ δ C h u) ∧
      g.TwoSolutionBound c A ξ B C h

end Geometry
end Tangential
