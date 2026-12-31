module
public import Waves.Cells

/-!
# Normal form estimates and the two Gaussian data

Sections 3 and 5 rescale both independent variables by √v₀. The normal
Neumann form on the half-line has no condition at zero on its test functions.
All Gaussian inequalities below quantify over whole continua of rates.
-/

@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped Topology ContDiff

abbrev LineJet := Line × Line
def LineDomain (S : Set ℝ) (u : LineJet) :=
  MemLp u.1 2 (volume.restrict S) ∧ MemLp u.2 2 (volume.restrict S) ∧
  IntegrableOn (fun s => |s| * u.1 s ^ 2) S ∧
  ∀ φ : Line, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∫ x in S, u.2 x * φ x) = -(∫ x in S, u.1 x * deriv φ x)
def lineMass (S : Set ℝ) (u : LineJet) := ∫ s in S, u.1 s ^ 2
def lineQ (S : Set ℝ) (V : Line) (u : LineJet) :=
  ∫ s in S, u.2 s ^ 2 + V s * u.1 s ^ 2
def cutPositive (f : Field) : Field := fun x => if 0 < x.1 then f x else 0
/-- No distribution supported at s=0 occurs in the derivatives of the zero extension. -/
def ZeroNormalTrace (v : Jet) :=
  WeakJet univ (cutPositive v.1, cutPositive v.2.1, cutPositive v.2.2)

def Gamma (f : Line) : Line :=
  fun s => if s = 0 then -deriv (deriv f) 0 else -deriv f s/s
def CompletelyMonotone (f : Line) :=
  ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), 0 ≤ Gamma^[n] f s
def crest (W : Field) : Line := fun s => W (s,0)
def crestK (W : Field) : Line := fun s => -dy (dy W) (s,0)
def Af (V f u : Line) : Line := fun s => -deriv (deriv u) s + (V s-2*f s)*u s
def dilation (f : Line) : Line := fun s => 3*f s/4 + s*deriv f s - 1/4
def WaveOrPulse (V : Line) (W : Field) :=
  (∃ L, Wave V W L) ∨ (Pulse V W ∧ Centered W)

namespace Cells
variable (c : Cells)
def TraceGap :=
  ∃ a : ℝ, 0 < a ∧ ∀ t U, Allowed t U → Matched U →
    ∀ v, CellForm t v → ZeroNormalTrace v → a*cellMass t v ≤ cellQ t U v
def V (s : ℝ) := 2 * c.upper (s / Real.sqrt c.v₀) / c.v₀
def normalized (W : Field) : Field := fun x =>
  W (x.1 / Real.sqrt c.v₀, x.2 / Real.sqrt c.v₀) / c.v₀
def NormalizedDeficit (w : Field) :=
  BoundedField w ∧ ContDiff ℝ 2 w ∧
  ∀ x, 0 ≤ w x ∧ -lap w x + c.V x.1 * w x = w x ^ 2

def CrestMonotonicity :=
  ∀ W, WaveOrPulse c.upper W →
    let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    (∀ s, 0 < k s) ∧ CompletelyMonotone (-Gamma c.V) ∧ CompletelyMonotone f ∧
    CompletelyMonotone k ∧ CompletelyMonotone (Gamma f - k) ∧
    AntitoneOn (f := k/f) (Ici 0) ∧ AntitoneOn (fun s => -Af c.V f k s / k s) (Ici 0)

def DilationSigns :=
  ∀ W, WaveOrPulse c.upper W →
    let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    let T := dilation f
    ∀ s : ℝ, 0 < s → deriv (T/k) s < 0 ∧
      0 < deriv (fun t => -Af c.V f T t / k t) s

def CrestGap :=
  ∀ W, WaveOrPulse c.upper W →
    let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    ∃ a : ℝ, 0 < a ∧ ∀ u, LineDomain (Ioi 0) u →
      (∫ s in Ioi (0 : ℝ), k s * u.1 s) = 0 →
      a * lineMass (Ioi 0) u ≤ lineQ (Ioi 0) (fun s => c.V s - 2*f s) u
end Cells

def budget (t : ℝ) := (5/11) / Real.sqrt (1+10*t/9) +
  (t-11/5)/125 + 4 * (7/20-t) * Real.exp (-6*t)
def gaussian (t s : ℝ) := Real.exp (-t*s^2/2)
def Egauss (s : ℝ) := Real.exp (-3*s^2/5)
def eGauss (s : ℝ) := Egauss s / Real.sqrt (∫ t, Egauss t ^ 2)
def κCone : ℝ := 21/10
def StepRates (γ : Line) :=
  ∃ breaks : Finset ℝ, ∀ t u : ℝ, 0 ≤ t → t ≤ u →
    (∀ b ∈ breaks, b ∉ Icc t u) → γ t = γ u

def RankTest (V g : Line) (γ ε : ℝ) :=
  let q := lineQ univ (fun s => V s - 2*g s)
  γ ∈ Icc (1/20 : ℝ) (3/2) ∧
  q (eGauss,deriv eGauss) ≤ 2*κCone*γ - κCone^2 - ε ∧
  ∀ v, LineDomain univ v → (∀ᵐ s : ℝ, v.1 (-s) = v.1 s) →
    ε * lineMass univ v ≤ q v - γ^2*lineMass univ v +
      (γ+κCone)^2 * (∫ s, v.1 s * eGauss s)^2

def sectionData (D : Field) (z : ℝ) : Pt :=
  (∫ s, D (s,z)*eGauss s, ∫ s, dy D (s,z)*eGauss s)
def average (w : Field) (z : ℝ) :=
  ∫ s : ℝ, Real.sqrt ((6/5)/tau) * gaussian (6/5) s * w (s,z)

namespace Cells
variable (c : Cells)
def Mixture :=
  ∀ w, c.NormalizedDeficit w → ∀ z : ℝ, ∃ η : Measure ℝ,
    IsFiniteMeasure η ∧ η (Iio 0) = 0 ∧ Integrable budget η ∧
    (∀ s, w (s,z) = ∫ t, gaussian t s ∂η) ∧ (∫ t, budget t ∂η) ≤ 1

def Section (v : Line) :=
  ∃ w, c.NormalizedDeficit w ∧ ∃ z, ∀ s, v s = w (s,z)

def RankBounds :=
  (∀ t : ℝ, 0 ≤ t → 0 < budget t) ∧
  ∃ ε : ℝ, 0 < ε ∧
    (∃ γ, RankTest c.V 0 γ ε) ∧
    (∃ γ : Line, StepRates γ ∧ ∀ t : ℝ, 0 ≤ t →
      RankTest c.V (fun s => gaussian t s / budget t) (γ t) ε) ∧
    (∀ v, c.Section v → ∃ γ, RankTest c.V v γ ε) ∧
    ∀ v u, c.Section v → c.Section u → ∃ γ, RankTest c.V (fun s => (v s + u s)/2) γ ε

def DifferenceField (w₁ w₂ : Field) (ν : ℝ) (D : Field) :=
  ContDiff ℝ 2 D ∧ (∀ x, -lap D x + (c.V x.1 - w₁ x - w₂ x)*D x = 0) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x, |D x| ≤ C * Real.exp (ν * |x.2|)

def TwoData :=
  ∃ ν : ℝ, 0 < ν ∧ ∀ w₁ w₂, c.NormalizedDeficit w₁ → c.NormalizedDeficit w₂ →
    ∀ z : ℝ,
    (∀ D D', c.DifferenceField w₁ w₂ ν D → c.DifferenceField w₁ w₂ ν D' →
      sectionData D z = sectionData D' z → D = D') ∧
    (average w₁ z = average w₂ z → deriv (average w₁) z = deriv (average w₂) z → w₁ = w₂)

def StressExhaustion (family : ℝ → Field) :=
  ∀ W, PositiveCell c.upper W → W = liftLine c.w₀ ∨ Translate W c.Q ∨
    ∃ H ∈ Ioo 0 c.HStar, Translate W (family H)
end Cells
end Tangential
