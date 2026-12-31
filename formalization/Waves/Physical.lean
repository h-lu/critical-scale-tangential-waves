module
public import Waves.Deformation
public import Waves.Selection
public import Waves.Oscillation

/-!
# Moving sections on the original Neumann domain
Sections 12.4–12.6. In R the coordinates are (y,s). The map to the physical
domain is (y,s) ↦ γ(y)+hs n(y). Both the mass and the form are deformed.
-/

@[expose] public noncomputable section
namespace Tangential.Geometry
open Set Filter MeasureTheory Deformation
open scoped Topology ContDiff
variable (g : Geometry)

def sectionPair (h : ℝ) (u R : Field) (y : ℝ) :=
  ∫ s in {s : ℝ | |h*s| < g.r₀}, u (y,s) * R (y,s) / (1+g.curvature y*h*s)

def UnitSection (h : ℝ) (R : Field) :=
  2*Real.sqrt h < g.r₀ ∧ ContDiff ℝ ∞ R ∧
  tsupport R ⊆ {z | |z.2| < 2 / Real.sqrt h} ∧
  (∀ y s, R (y+g.ell,s) = R (y,s)) ∧ (∀ y, g.sectionPair h R R y = 1)

def Sections (c : Cells) (A : ℝ → Field) (h : Steps) (u R : Solutions) :=
  (∀ᶠ n in atTop, g.UnitSection (h n) (R n)) ∧
  (∀ i j : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ y s,
    h n ^ i * |mixed (R n) i j (y,s)| ≤ C * Real.exp (-a*|s|)) ∧
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : ℝ, ∀ center : ℕ → ℝ, Tendsto center atTop (𝓝 y) →
    ∀ W, LocalSmooth (fun n => g.Scaled A (h (φ n)) (u (φ n)) (center n)) W →
    let b := g.b c y
    Matched (c.U W) ∧ ∃ r, Direction c W r ∧
      LocalSmooth (fun n x => R (φ n) (center n + h (φ n)*x.2,x.1))
        (fun x => Real.sqrt b * r (b*x.1,b*x.2))

def tubeField (h : ℝ) (v : Field) : Field := fun x => v (g.tube x.1 (h*x.2))
def projected (h : ℝ) (R v : Field) := g.sectionPair h (g.tubeField h v) R

def reflectedD (h : ℝ) (R : Field) (v : Double) :=
  HOne g.Ω v.1 ∧ HOne g.Ω v.2 ∧
  (∀ᵐ x ∂volume.restrict {x ∈ g.Ω | g.r₀ ≤ g.distCurve x}, v.2.1 x = -v.1.1 x) ∧
  ∀ᵐ z ∂volume.restrict {z : Pt | |h*z.2| < g.r₀},
    g.tubeField h v.2.1 z = 2 * g.projected h R v.1.1 z.1 * R z - g.tubeField h v.1.1 z

def reflectedMass (η : ℝ) (v : Double) := mean η (g.mass v.1) (g.mass v.2)
def reflectedForm (h : ℝ) (u : Field) (η : ℝ) (v : Double) :=
  mean η (g.Q h u v.1) (g.Q h u v.2)
def reflectedLevel (h : ℝ) (u R : Field) (η : ℝ) :=
  level (g.reflectedD h R) (g.reflectedMass η) (g.reflectedForm h u η)

def reflectedMode (h : ℝ) (u R : Field) (η eigen : ℝ) (v : Double) :=
  let q := fun x => g.reflectedForm h u η x - eigen * g.reflectedMass η x
  kernel (g.reflectedD h R) (g.reflectedMass η) q v

def pData (h : ℝ) (R v : Field) (η y : ℝ) : Pt :=
  let q := g.projected h R v
  (q y,h * deriv q y - 2*η*h*g.projected h (dx R) v y)

def rGaussian (c : Cells) (ξ : Line) (h : ℝ) (R : Field) (y : ℝ) :=
  ∫ s : ℝ, ξ (Real.sqrt h * s) * Real.exp (-3 * (g.b c y)^2 * s^2 / 5) * R (y,s)

def Marked (c : Cells) (ξ : Line) (h : ℝ) (R v : Field) (η : ℝ) :=
  ∀ y,
    let a := g.rGaussian c ξ h R
    let p := g.pData h R v η y
    0 < a y ∧ p ≠ 0 ∧
      (η = 1 → Avoids (a y * p.1,a y * p.2 + h * deriv a y * p.1)
        (g.dataPair c ξ h v y))

def SameLevel (c : Cells) (A : ℝ → Field) :=
  ∀ B : ℝ, 0 < B → ∀ h u, g.SequenceBound A B h u →
    (∃ R, g.Sections c A h u R) ∧
    ∀ R, g.Sections c A h u R →
      let l := fun n => g.reflectedLevel (h n) (u n) (R n)
      (∀ᶠ n in atTop, ∀ i : ℕ, 1 ≤ i →
        l n 1 i = g.eigenvalue (h n) (u n) i ∧
        ContinuousOn (fun η => l n η i) (Icc 0 1)) ∧
      (∀ i : ℕ → ℕ, (∀ n, 1 ≤ i n) → Tendsto (fun n => l n 1 (i n)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ η ∈ Icc (0 : ℝ) 1, |l n η (i n)| < ε) ∧
      ∀ ξ, GaussianCutoff ξ → ∀ eigen : Steps, Tendsto eigen atTop (𝓝 0) →
        ∀ᶠ n in atTop, ∀ η ∈ Icc (0 : ℝ) 1, ∀ v,
          g.reflectedMode (h n) (u n) (R n) η (eigen n) v →
          ∃ f : Field, ContDiffOn ℝ ∞ f g.Ω ∧ f =ᵐ[volume.restrict g.Ω] v.1.1 ∧
            g.Marked c ξ (h n) (R n) f η

end Tangential.Geometry
