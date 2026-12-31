module
public import Waves.Cells

/-!
# Floquet boundary conditions and the approach to the pulse

Quasiperiodic H¹ functions are represented by distributional jets on the
cover. Smooth eigenfunctions satisfy the same multiplier for the value and
the z derivative. Direction counts use complex coefficients.
-/

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev CField := Pt → ℂ
abbrev CJet := CField × CField × CField

def splitJet (f : ℂ → ℝ) (v : CJet) : Jet :=
  (f ∘ v.1, f ∘ v.2.1, f ∘ v.2.2)
def reJet := splitJet Complex.re
def imJet := splitJet Complex.im
def multiplier (β : ℝ) : ℂ := Complex.exp ((tau * β : ℝ) * Complex.I)
def Twisted (T β : ℝ) (v : CField) :=
  ∀ s z : ℝ, v (s,z+T) = multiplier β * v (s,z)

def TwistDomain (T β : ℝ) (v : CJet) :=
  0 < T ∧ Twisted T β v.1 ∧ Twisted T β v.2.1 ∧ Twisted T β v.2.2 ∧
  WeakJet univ (reJet v) ∧ WeakJet univ (imJet v) ∧
  Confined (slab T) (reJet v) ∧ Confined (slab T) (imJet v)

def twistMass (T : ℝ) (v : CJet) :=
  sqMass (slab T) (reJet v).1 + sqMass (slab T) (imJet v).1
def twistQ (T : ℝ) (U : Field) (v : CJet) :=
  cellQ (some T) U (reJet v) + cellQ (some T) U (imJet v)

def twistBelow (T β : ℝ) (U : Field) :=
  Below (TwistDomain T β) (twistMass T) (twistQ T U)

def cdy (v : CField) (x : Pt) := deriv (fun t => v (x.1,t)) x.2
def cLap (v : CField) (x : Pt) :=
  (lap (Complex.re ∘ v) x : ℂ) + Complex.I * lap (Complex.im ∘ v) x
def TwistEquation (T β : ℝ) (U : Field) (a : ℝ) (v : CField) :=
  ContDiff ℝ 2 v ∧ Twisted T β v ∧ Twisted T β (cdy v) ∧
  MemLp v 2 (volume.restrict (slab T)) ∧
  ∀ x, -cLap v x + (2*U x : ℝ) * v x = (a : ℂ) * v x

def TwistMode (T β : ℝ) (U : Field) (a : ℝ) (v : CField) :=
  TwistEquation T β U a v ∧ v ≠ 0
def IntegerTwist (β : ℝ) := ∃ n : ℤ, β = n
def twistLevel (T β : ℝ) (U : Field) (i : ℕ) :=
  sInf {a | Directions ℂ (twistBelow T β U a) i}

/-- A check on the entire ordered complex spectrum (counted from one). -/
def TwistSpectrum (T β : ℝ) (U : Field) :=
  let l := twistLevel T β U
  MonotoneOn l (Ici 1) ∧ Tendsto l atTop atTop ∧
  (∀ i : ℕ, 1 ≤ i → ∃ v, TwistMode T β U (l i) v) ∧
  ∀ a : ℝ, (∃ d, Exactly {i : ℕ | 1 ≤ i ∧ l i < a} d ∧ Count ℂ (twistBelow T β U a) d) ∧
    (∃ d, Exactly {i : ℕ | 1 ≤ i ∧ l i = a} d ∧ Count ℂ (TwistMode T β U a) d)

def EquivalentAt (f g : Line) (l : Filter ℝ) :=
  (∀ᶠ x in l, g x ≠ 0) ∧ Tendsto (fun x => f x / g x) l (𝓝 1)

namespace Cells
variable (c : Cells)
def AllTwists :=
  (∀ W, Pulse c.upper W → Count ℝ (Negative none (c.U W)) 1) ∧
  ∀ W L, Wave c.upper W L → ∀ β : ℝ,
    let U := c.U W
    TwistSpectrum L β U ∧
    (IntegerTwist β → Count ℂ (twistBelow L β U 0) 1 ∧
      Count ℂ (TwistMode L β U 0) 1 ∧
      ∀ v, TwistEquation L β U 0 v ↔ ∃ a : ℂ, ∀ x, v x = a * dy W x) ∧
    (¬ IntegerTwist β → Count ℂ (twistBelow L β U 0) 2 ∧
      Count ℂ (TwistMode L β U 0) 0)

def Mz := sqMass univ (dy c.Q)
def CQ :=
  (∫ t : ℝ, Real.exp (c.μ*t) * ∫ s : ℝ, c.Q (s,t)^2 * c.φplus s) / (2*c.μ)
def leadingBand (L β : ℝ) : ℝ :=
  -(2 * c.μ^3 * c.CQ^2 / c.Mz) * ‖1 - multiplier β‖^2 * Real.exp (-c.μ * L)

/-- Uniform relative error, allowing the twist to approach an integer with L. -/
def LongPeriod :=
  0 < c.CQ ∧ 0 < c.Mz ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ β : ℝ, ¬ IntegerTwist β →
    let e := twistLevel L β (c.U (c.W L)) 2
    c.leadingBand L β < 0 ∧ |e / c.leadingBand L β - 1| ≤ ε) ∧
  EquivalentAt id (fun H => 2*c.μ^2*c.CQ^2*Real.exp (-c.μ*c.L H)) (𝓝[>] 0) ∧
  Tendsto (fun H => H * deriv c.L H) (𝓝[>] 0) (𝓝 (-1/c.μ)) ∧
  EquivalentAt (fun H => c.jMax - c.j H) (fun H => H*c.L H/tau) (𝓝[>] 0) ∧
  EquivalentAt c.k (fun j => tau*c.μ / Real.log (1/(c.jMax-j))) (𝓝[<] c.jMax) ∧
  EquivalentAt (deriv c.k)
    (fun j => -tau*c.μ / ((c.jMax-j) * Real.log (1/(c.jMax-j))^2)) (𝓝[<] c.jMax) ∧
  ∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b

def CellTheory := c.Planar ∧ c.StressFamily ∧ c.FrequencyLaw ∧ c.AllTwists ∧ c.LongPeriod
end Cells
end Tangential
