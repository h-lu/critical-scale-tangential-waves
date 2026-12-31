module
public import Waves.Graph

/-! # The simple normal mode and the local periodic branch, Proposition 2.5 -/

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

def AnglePDE (V : Line) (F : Field) (k : ℝ) :=
  ContDiff ℝ 2 F ∧ Period F tau ∧ GraphDomain (graphJet F) ∧
  ∀ x, -dx (dx F) x - k^2*dy (dy F) x + 2*V x.1*F x = F x ^ 2

def AngleSpectrum (V : Line) (F : Field) (k : ℝ) :=
  let q := fun v : Jet => ∫ x in slab tau, v.2.1 x ^ 2 + k^2 * v.2.2 x ^ 2 +
    (2*V x.1-2*F x) * v.1 x ^ 2
  Count ℝ (Below (CellForm (some tau)) (cellMass (some tau)) q 0) 1 ∧
  (∀ v : Field, (ContDiff ℝ 2 v ∧ Period v tau ∧ MemLp v 2 (volume.restrict (slab tau)) ∧
    ∀ x, -dx (dx v) x - k^2 * dy (dy v) x + (2*V x.1-2*F x)*v x = 0) ↔
      ∃ a : ℝ, v = a • dy F)

namespace Cells
variable (c : Cells)

def ZEquation (t : ℝ) (Z : Line) :=
  ContDiff ℝ 2 Z ∧ MemLp Z 2 ∧
    ∀ s, -deriv (deriv Z) s + (2*c.lower s + t*c.a)*Z s = c.φ s ^ 2

def q₀ := ∫ s, c.φ s ^ 3
def coupling (Z : Line) := ∫ s, Z s * c.φ s ^ 2
def cubic (Z₀ Z₄ : Line) := -c.coupling Z₀ - c.coupling Z₄/2
def amplitude (F : Field) :=
  2 * (∫ x in slab tau, (F x-c.w₀ x.1)*c.φ x.1*Real.cos x.2) / tau
def expansion (Z₀ Z₄ : Line) (a : ℝ) : Field := fun x =>
  c.w₀ x.1 + a*c.φ x.1*Real.cos x.2 +
    a^2/2 * (Z₀ x.1 + Z₄ x.1 * Real.cos (2*x.2))

def LocalBranch :=
  ∃ Z₀ Z₄ : Line, c.ZEquation 0 Z₀ ∧ c.ZEquation 4 Z₄ ∧
    let g := c.cubic Z₀ Z₄
    0 < 29*c.q₀^2/(48*c.a) ∧ 29*c.q₀^2/(48*c.a) ≤ g ∧
    ∃ (F : ℝ → Field) (ε C : ℝ), 0 < ε ∧ ε < c.kStar ∧ 0 < C ∧
      F c.kStar = liftLine c.w₀ ∧
      Tendsto (fun k => graphNorm (graphJet (F k - liftLine c.w₀)))
        (𝓝[<] c.kStar) (𝓝 0) ∧
      (∀ k ∈ Ioo (c.kStar-ε) c.kStar,
        let a := c.amplitude (F k)
        0 < a ∧ AnglePDE c.upper (F k) k ∧ (∀ x, 0 < F k x) ∧ EvenZ (F k) ∧
        (∀ s, ∀ α ∈ Ioo 0 Real.pi, dy (F k) (s,α) < 0) ∧
        graphNorm (graphJet (F k - c.expansion Z₀ Z₄ a)) ≤ C*a^3 ∧
        |k^2 - c.a + g*a^2| ≤ C*a^4 ∧ AngleSpectrum c.upper (F k) k) ∧
      (∀ k G, AnglePDE c.upper G k → EvenZ G → Varies G →
        |k-c.kStar| + graphNorm (graphJet (G-liftLine c.w₀)) < ε →
        k < c.kStar ∧ (G = F k ∨ G = shift (F k) Real.pi)) ∧
      let j := fun k => k * sqMass (slab tau) (dy (F k)) / tau
      j c.kStar = 0 ∧ HasDerivWithinAt j (-c.a/g) (Iic c.kStar) c.kStar

end Cells
end Tangential
