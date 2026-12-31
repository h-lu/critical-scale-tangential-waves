module
public import Mathlib

-- Copyright 2026 Haibo Lu. SPDX-License-Identifier: Apache-2.0
/-! Critical-scale tangential waves. Standalone statement for all 36 targets.
The source labels identify the original declaration blocks. Only target proofs are holes.
Local instances retain the names and terms of the auxiliary proofs generated separately in each
original module. Their scope ends with the corresponding namespace. -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Tangential  -- Waves/Analysis.lean
abbrev Pt := ℝ × ℝ
abbrev Field := Pt → ℝ
abbrev Line := ℝ → ℝ
abbrev Jet := Field × Field × Field
def tau : ℝ := 2 * Real.pi
def dot2 (x y : Pt) : ℝ := x.1 * y.1 + x.2 * y.2
def mag (x : Pt) := Real.sqrt (dot2 x x)
def dx (u : Field) (x : Pt) := deriv (fun t => u (t,x.2)) x.1
def dy (u : Field) (x : Pt) := deriv (fun t => u (x.1,t)) x.2
def grad (u : Field) (x : Pt) : Pt := (dx u x, dy u x)
def lap (u : Field) : Field := dx (dx u) + dy (dy u)
def mixed (u : Field) (i j : ℕ) (x : Pt) := iteratedDeriv i (fun a => iteratedDeriv j (fun b => u (a,b)) x.2) x.1
def SmoothNear (S : Set Pt) (u : Field) := ∀ x ∈ S, ContDiffAt ℝ ∞ u x
def Uniform (S : Set Pt) (u : Field) (B : ℝ) := ∀ x ∈ S, |u x| ≤ B
def supAbs (S : Set Pt) (u : Field) := sSup ((fun x => |u x|) '' S)
def BoundedField (u : Field) := ∃ B : ℝ, Uniform univ u B
def sqMass (S : Set Pt) (u : Field) := ∫ x in S, (u x)^2
def l2Norm (S : Set Pt) (u : Field) := Real.sqrt (sqMass S u)
def slab (T : ℝ) : Set Pt := {x | x.2 ∈ Ioo 0 T}
def shift (u : Field) (a : ℝ) : Field := fun x => u (x.1,x.2+a)
def Translate (u v : Field) := ∃ a : ℝ, u = shift v a
def Period (u : Field) (T : ℝ) := shift u T = u
def Least (u : Field) (L : ℝ) := 0 < L ∧ Period u L ∧ ∀ t : ℝ, 0 < t → Period u t → L ≤ t
def SameAngle (T a b : ℝ) := ∃ m : ℤ, a - b = m * T
def Varies (u : Field) := ∃ s z t : ℝ, u (s,z) ≠ u (s,t)
def liftLine (v : Line) : Field := fun x => v x.1
def Exactly {α : Type} (s : Set α) (n : ℕ) := s.Finite ∧ s.ncard = n
def Small (P : ℝ → Prop) := ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, P h
def Estimate (P : ℝ → ℝ → Prop) := ∃ C : ℝ, 0 < C ∧ Small (P C)
def Flat (P : ℝ → ℝ → Prop) := ∀ m : ℝ, 0 < m → Estimate fun C h => P (C * h ^ m) h
def Directions (𝕜 : Type) [FieldClass : NontriviallyNormedField 𝕜] {E : Type} [AddCommGroup E] [Module 𝕜 E] (P : E → Prop) (d : ℕ) := ∃ b : Fin d → E, ∀ a : Fin d → 𝕜, a ≠ 0 → P (∑ i, a i • b i)
def Count (𝕜 : Type) [NontriviallyNormedField 𝕜] {E : Type} [AddCommGroup E] [Module 𝕜 E] (P : E → Prop) (d : ℕ) := Directions 𝕜 P d ∧ ¬ Directions 𝕜 P (d+1)
def testOn (S : Set Pt) (φ : Field) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ S
def WeakJet (S : Set Pt) (v : Jet) := LocallyIntegrableOn v.1 S ∧ LocallyIntegrableOn v.2.1 S ∧ LocallyIntegrableOn v.2.2 S ∧ ∀ φ, testOn S φ →
    (∫ x in S, v.2.1 x * φ x) = -(∫ x in S, v.1 x * dx φ x) ∧ (∫ x in S, v.2.2 x * φ x) = -(∫ x in S, v.1 x * dy φ x)
def SquareJet (S : Set Pt) (v : Jet) := MemLp v.1 2 (volume.restrict S) ∧ MemLp v.2.1 2 (volume.restrict S) ∧ MemLp v.2.2 2 (volume.restrict S)
def HOne (S : Set Pt) (v : Jet) := WeakJet S v ∧ SquareJet S v
def Confined (S : Set Pt) (v : Jet) := SquareJet S v ∧ IntegrableOn (fun x => |x.1| * v.1 x ^ 2) S
def PeriodJet (T : ℝ) (v : Jet) := Period v.1 T ∧ Period v.2.1 T ∧ Period v.2.2 T
def region : Option ℝ → Set Pt
  | none => univ
  | some T => slab T
def Allowed : Option ℝ → Field → Prop
  | none, _ => True
  | some T, u => 0 < T ∧ Period u T
def CellForm (t : Option ℝ) (v : Jet) := WeakJet univ v ∧ Confined (region t) v ∧
    match t with
    | none => True
    | some T => 0 < T ∧ PeriodJet T v
def form (S : Set Pt) (diff : ℝ) (potential : Field) (v : Jet) := ∫ x in S, diff * (v.2.1 x ^ 2 + v.2.2 x ^ 2) + potential x * v.1 x ^ 2
def Below {E : Type} (D : E → Prop) (m q : E → ℝ) (a : ℝ) (v : E) := D v ∧ 0 < m v ∧ q v < a * m v
def level {E : Type} [AddCommGroup E] [Module ℝ E] (D : E → Prop) (m q : E → ℝ) (i : ℕ) := sInf {a | Directions ℝ (Below D m q a) i}
def Ordered {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (D : E → Prop) (m q : E → ℝ) (mode : ℝ → F → Prop) (l : ℕ → ℝ) :=
  MonotoneOn l (Ici 1) ∧ Tendsto l atTop atTop ∧ (∀ i : ℕ, 1 ≤ i → l i = level D m q i ∧ ∃ v, mode (l i) v) ∧
  (∀ a : ℝ, ∃ d : ℕ, Exactly {i : ℕ | 1 ≤ i ∧ l i < a} d ∧ Count ℝ (Below D m q a) d) ∧ ∀ a : ℝ, ∃ d : ℕ, Exactly {i : ℕ | 1 ≤ i ∧ l i = a} d ∧ Count ℝ (mode a) d
def cellQ (t : Option ℝ) (U : Field) := form (region t) 1 (fun x => 2 * U x)
def cellMass (t : Option ℝ) (v : Jet) := sqMass (region t) v.1
def Negative (t : Option ℝ) (U : Field) := Below (CellForm t) (cellMass t) (cellQ t U) 0
def CellKernel (t : Option ℝ) (U v : Field) := ContDiff ℝ 2 v ∧ Allowed t v ∧ MemLp v 2 (volume.restrict (region t)) ∧ ∀ x, -lap v x + 2 * U x * v x = 0
def IndexKernel (t : Option ℝ) (U W : Field) (d : ℕ) := Count ℝ (Negative t U) d ∧ dy W ≠ 0 ∧ ∀ v, CellKernel t U v ↔ ∃ a : ℝ, v = a • dy W
def InfiniteIndex (U : Field) := ∀ d, Directions ℝ (Negative none U) d
end Tangential

namespace Tangential  -- Waves/Cells.lean
local instance Matched._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def Matched (U : Field) := ContDiff ℝ 2 U ∧ (∀ x, -lap U x + U x ^ 2 = x.1 ^ 2) ∧ BoundedField (fun x => U x - |x.1|)
def MatchedLine (V : Line) := ContDiff ℝ 2 V ∧ (∀ s, -deriv (deriv V) s + V s ^ 2 = s^2) ∧ ∃ B : ℝ, ∀ s, |V s - (|s|)| ≤ B
def DeficitPDE (V : Line) (W : Field) := ContDiff ℝ 2 W ∧ ∀ x, -lap W x + 2 * V x.1 * W x = W x ^ 2
def PositiveCell (V : Line) (W : Field) := DeficitPDE V W ∧ BoundedField W ∧ ∀ x, 0 < W x
def NormalShape (W : Field) := (∀ x, 0 < W x) ∧ (∀ s z, W (-s,z) = W (s,z)) ∧ ∀ s z, 0 < s → dx W (s,z) < 0
def Centered (W : Field) := ∃ s, ∀ x, W x ≤ W (s,0)
def EvenZ (W : Field) := ∀ s z, W (s,-z) = W (s,z)
def Decays (W : Field) := ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ mag x → |W x| < ε
def Pulse (V : Line) (W : Field) := PositiveCell V W ∧ Integrable (fun x => dx W x ^ 2 + dy W x ^ 2 + 2 * V x.1 * W x ^ 2)
def Wave (V : Line) (W : Field) (L : ℝ) := PositiveCell V W ∧ 0 < L ∧ Period W L ∧ EvenZ W ∧ ∀ s : ℝ, ∀ z ∈ Ioo 0 (L/2), dy W (s,z) < 0
def LineMode (V : Line) (a : ℝ) (v : Line) := ContDiff ℝ 2 v ∧ MemLp v 2 ∧ 0 < (∫ s, v s ^ 2) ∧ ∀ s, -deriv (deriv v) s + 2 * V s * v s = a * v s
def LineSpectrum (V : Line) (first : ℝ) (φ : Line) := ∃ (l : ℕ → ℝ) (e : ℕ → Line), StrictMonoOn l (Ici 1) ∧
    Tendsto l atTop atTop ∧ l 1 = first ∧ 0 < l 2 ∧ e 1 = φ ∧ (∀ s, 0 < φ s) ∧ (∀ i : ℕ, 1 ≤ i → LineMode V (l i) (e i) ∧ (∫ s, e i s ^ 2) = 1) ∧
    (∀ a v, LineMode V a v → ∃ i : ℕ, 1 ≤ i ∧ a = l i ∧ ∃ c : ℝ, v = c • e i) ∧ ∀ f : Line, MemLp f 2 → (∀ i : ℕ, 1 ≤ i → (∫ s, f s * e i s) = 0) → f =ᵐ[volume] 0
structure Cells where
  upper : Line
  lower : Line
  a : ℝ
  μ : ℝ
  φ : Line
  φplus : Line
  Q : Field
  W : ℝ → Field
  B₂ : ℝ
  L : Line
  k : Line
namespace Cells
variable (c : Cells)
def w₀ := c.upper - c.lower
def v₀ := 2 * c.upper 0
def kStar := Real.sqrt c.a
def LStar := tau / c.kStar
def U (W : Field) := liftLine c.upper - W
def Lines := MatchedLine c.upper ∧ MatchedLine c.lower ∧ (∀ V, MatchedLine V ↔ V = c.upper ∨ V = c.lower) ∧ ContDiff ℝ ∞ c.upper ∧ ContDiff ℝ ∞ c.lower ∧
  (∀ s, |s| < c.upper s ∧ c.lower s < c.upper s ∧ c.upper (-s) = c.upper s ∧ c.lower (-s) = c.lower s) ∧ c.lower 0 < 0 ∧ (∀ s : ℝ, 0 < s → 0 < deriv c.upper s ∧ 0 < deriv c.lower s) ∧
  (∀ w : Line, PositiveCell c.upper (liftLine w) ↔ w = c.w₀) ∧ 0 < c.a ∧ 0 < c.μ ∧ LineSpectrum c.lower (-c.a) c.φ ∧ LineSpectrum c.upper (c.μ^2) c.φplus
def Reduction := (∀ W, Matched (c.U W) ↔ W = 0 ∨ PositiveCell c.upper W) ∧ (∀ W, PositiveCell c.upper W → NormalShape W ∧ ContDiff ℝ ∞ W) ∧
  ∀ B b : ℝ, 0 < B → 0 < b → ∀ i j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell c.upper W → Uniform univ W B → ∀ x, |mixed W i j x| ≤ C * Real.exp (-b * |x.1|)
def AmplitudeBound := 0 < c.B₂ ∧ (∀ W, PositiveCell c.upper W → c.v₀ ≤ supAbs univ W ∧ supAbs univ W ≤ c.B₂) ∧ (∀ t U, Allowed t U → Matched U →
    ((∀ v, CellForm t v → 0 ≤ cellQ t U v) ↔ U = liftLine c.upper)) ∧ ∀ T : ℝ, 0 < T → 2*c.B₂ - c.v₀ < (tau/T)^2 → ∀ U, Matched U → Period U T → ¬ Varies U
def PulseStatement := (∀ W, Pulse c.upper W ↔ PositiveCell c.upper W ∧ Decays W) ∧ (∀ W, Pulse c.upper W ∧ Centered W ↔ W = c.Q) ∧
  EvenZ c.Q ∧ (∀ s z : ℝ, 0 < z → dy c.Q (s,z) < 0) ∧ IndexKernel none (c.U c.Q) c.Q 1 ∧ ∀ W, Pulse c.upper W → Translate W c.Q ∧ IndexKernel none (c.U W) W 1
def WaveStatement := (∀ L : ℝ, c.LStar < L → Wave c.upper (c.W L) L ∧ Centered (c.W L) ∧ Least (c.W L) L ∧ (∀ W, PositiveCell c.upper W → Centered W → Least W L → W = c.W L) ∧
    (∀ a b, shift (c.W L) a = shift (c.W L) b ↔ SameAngle L a b)) ∧ (∀ W L, Wave c.upper W L → c.LStar < L ∧ W = c.W L) ∧
  ∀ W L, PositiveCell c.upper W → Least W L → c.LStar < L ∧ Translate W (c.W L) ∧ InfiniteIndex (c.U W) ∧ ¬ MemLp (dy W) 2
def Exhaustion := ∀ U : Field, Matched U ↔ U = liftLine c.upper ∨ U = liftLine c.lower ∨ Translate (liftLine c.upper - U) c.Q ∨ ∃ L : ℝ, c.LStar < L ∧ Translate (liftLine c.upper - U) (c.W L)
def Cylinders := ∀ T : ℝ, 0 < T → (∀ W, (Matched (c.U W) ∧ Period W T ∧ Varies W) ↔ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) < T / c.LStar ∧ Translate W (c.W (T/n))) ∧
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) < T / c.LStar → ∀ W, Translate W (c.W (T/n)) → Least W (T/n) ∧ IndexKernel (some T) (c.U W) W (2*n-1)
def LineCounts := (∀ t v, CellForm t v → 0 < cellMass t v → c.μ^2 * cellMass t v ≤ cellQ t (liftLine c.upper) v) ∧ (∀ t, Allowed t (liftLine c.upper) → Count ℝ (Negative t (liftLine c.upper)) 0 ∧
    Count ℝ (fun v => CellKernel t (liftLine c.upper) v ∧ v ≠ 0) 0) ∧ InfiniteIndex (liftLine c.lower) ∧ ∀ T : ℝ, 0 < T → let E := fun j : ℤ => -c.a + (tau * j / T)^2
    let Uminus := liftLine c.lower
    let Qminus := cellQ (some T) Uminus
    (∀ a : ℝ, a ≤ 0 → ∃ d : ℕ, Exactly {j | E j < a} d ∧ Count ℝ (Below (CellForm (some T)) (cellMass (some T)) Qminus a) d ∧
      ∃ m : ℕ, Exactly {j | E j = a} m ∧ Count ℝ (fun v => CellKernel (some T) (fun x => Uminus x - a/2) v ∧ v ≠ 0) m) ∧
    (∀ n : ℕ, 1 ≤ n → T = n * c.LStar → Count ℝ (fun v => CellKernel (some T) Uminus v ∧ v ≠ 0) 2 ∧ ¬ ∃ W, Wave c.upper W (T/n))
def Planar := c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧ c.PulseStatement ∧ c.WaveStatement ∧ c.Exhaustion ∧ c.Cylinders ∧ c.LineCounts
def stress (W : Field) (z : ℝ) := ∫ s : ℝ, dx W (s,z)^2/2 - dy W (s,z)^2/2 + c.upper s * W (s,z)^2 - W (s,z)^3/3
def HStar := c.stress (liftLine c.w₀) 0
def WH (H : ℝ) := c.W (c.L H)
def flux (L : ℝ) := sqMass (slab L) (dy (c.W L)) / tau
def jMax := sqMass univ (dy c.Q) / tau
def j (H : ℝ) := if H = 0 then c.jMax else if H = c.HStar then 0 else c.flux (c.L H)
def F (j : ℝ) : Field := if j = 0 then liftLine c.w₀ else fun x => c.W (tau / c.k j) (x.1,x.2 / c.k j)
def angleProfile (family : ℝ → Field) (H : ℝ) : Field := fun x => family H (x.1,x.2*c.L H/tau)
def lengthStress (L : ℝ) := c.stress (c.W L) 0
end Cells
def graphData (f : Field) : Fin 7 → Field := ![f, dx f, dy f, dx (dx f), dx (dy f), dy (dy f), fun x => x.1 * f x]
abbrev AngleL2 := Lp ℝ 2 (volume.restrict (slab tau))
def AnalyticProfiles (p : ℝ → Field) (S : Set ℝ) := ∃ e : ℝ → Fin 7 → AngleL2, AnalyticOnNhd ℝ e S ∧ ∀ t ∈ S,
    ContDiff ℝ 2 (p t) ∧ Period (p t) tau ∧ ∀ i, (e t i : Pt → ℝ) =ᵐ[volume.restrict (slab tau)] graphData (p t) i
namespace Cells
variable (c : Cells)
def ByStress (family : ℝ → Field) := 0 < c.HStar ∧ c.HStar = (∫ s, c.w₀ s ^ 3) / 6 ∧ (∀ W, PositiveCell c.upper W → ∀ z, c.stress W z = c.stress W 0) ∧ (∀ W, Pulse c.upper W → c.stress W 0 = 0) ∧
  (∀ H ∈ Ioo 0 c.HStar, Wave c.upper (family H) (c.L H) ∧ Least (family H) (c.L H) ∧ c.stress (family H) 0 = H ∧ ∀ W L, Wave c.upper W L → c.stress W 0 = H → W = family H ∧ L = c.L H) ∧
  (∀ W L, Wave c.upper W L → ∃ H ∈ Ioo 0 c.HStar, W = family H ∧ L = c.L H) ∧ AnalyticOnNhd ℝ c.L (Ioo 0 c.HStar) ∧ AnalyticProfiles (c.angleProfile family) (Ioo 0 c.HStar) ∧
  Tendsto c.L (𝓝[>] 0) atTop ∧ Tendsto c.L (𝓝[<] c.HStar) (𝓝 c.LStar) ∧ (∀ L ∈ Ioi c.LStar, ∃ W, Wave c.upper W L) ∧
  (∀ W, Pulse c.upper W ∧ Centered W ↔ W = c.Q) ∧ (∃ A b R : ℝ, 0 < A ∧ 0 < b ∧ c.LStar < R ∧ ∀ L : ℝ, R ≤ L → (∃! W, Wave c.upper W L) ∧ ∀ W, Wave c.upper W L →
      ∀ s z : ℝ, |z| ≤ L/2 → |W (s,z) - c.Q (s,z)| ≤ A * Real.exp (-b*L)) ∧ (∀ᶠ H in 𝓝[>] (0 : ℝ), deriv c.L H < 0) ∧ (∀ᶠ H in 𝓝[<] c.HStar, deriv c.L H < 0)
def StressFamily := c.ByStress c.WH
def FrequencyLaw := BijOn c.L (Ioo 0 c.HStar) (Ioi c.LStar) ∧ AnalyticOnNhd ℝ c.lengthStress (Ioi c.LStar) ∧ (∀ L ∈ Ioi c.LStar, c.L (c.lengthStress L) = L) ∧
  (∀ H ∈ Ioo 0 c.HStar, deriv c.L H < 0 ∧ HasDerivAt c.j (-c.L H / tau) H ∧ c.k (c.j H) = tau / c.L H) ∧ 0 < c.jMax ∧ ContinuousOn c.j (Icc 0 c.HStar) ∧
  StrictAntiOn c.j (Icc 0 c.HStar) ∧ BijOn c.j (Icc 0 c.HStar) (Icc 0 c.jMax) ∧ StrictMonoOn c.flux (Ioi c.LStar) ∧ BijOn c.flux (Ioi c.LStar) (Ioo 0 c.jMax) ∧
  c.k 0 = c.kStar ∧ c.k c.jMax = 0 ∧ ContinuousOn c.k (Icc 0 c.jMax) ∧ AnalyticOnNhd ℝ c.k (Ico 0 c.jMax) ∧ (∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b) ∧
  (∀ j ∈ Ioo 0 c.jMax, 0 < c.k j ∧ Period (c.F j) tau ∧ c.flux (tau / c.k j) = j ∧ ∀ x, -dx (dx (c.F j)) x - c.k j ^ 2 * dy (dy (c.F j)) x +
      2*c.upper x.1*c.F j x = c.F j x ^ 2) ∧ ∃ p : ℝ → Field, AnalyticProfiles p (Ico 0 (Real.sqrt c.jMax)) ∧ ∀ a ∈ Ico 0 (Real.sqrt c.jMax), p a = c.F (a^2)
end Cells
end Tangential

namespace Tangential  -- Waves/Domain.lean
local instance hOf._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance hOf._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
def hOf (ε : ℝ) := ε ^ (2 / 3 : ℝ)
def third (κ : ℝ) := κ ^ (1 / 3 : ℝ)
def twoThirds (κ : ℝ) := κ ^ (2 / 3 : ℝ)
def fourThirds (κ : ℝ) := κ ^ (4 / 3 : ℝ)
def Defines (Ω : Set Pt) (x : Pt) (f : Field) := f x = 0 ∧ 0 < mag (grad f x) ∧ ∃ O : Set Pt, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ f O ∧ ∀ z ∈ O, z ∈ Ω ↔ f z < 0
def Classical (Ω : Set Pt) (u : Field) := ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω
def Neumann (Ω : Set Pt) (u : Field) := ∀ x ∈ frontier Ω, ∀ f, Defines Ω x f → fderivWithin ℝ u (closure Ω) x ((mag (grad f x))⁻¹ • grad f x) = 0
def Crossing (Ω : Set Pt) (p q : Field) := IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ (∀ x ∈ frontier Ω, ∃ f, Defines Ω x f) ∧
  ContDiffOn ℝ ∞ p (closure Ω) ∧ ContDiffOn ℝ ∞ q (closure Ω) ∧ let zeroSet := {x ∈ closure Ω | q x = 0}
  IsCompact zeroSet ∧ zeroSet ⊆ Ω ∧ (∀ x ∈ zeroSet, 0 < mag (grad q x)) ∧
    ∃ f : ℝ → Pt, ContDiff ℝ ∞ f ∧ range f = zeroSet ∧ Function.Periodic f 1 ∧ (∀ t, 0 < mag (deriv f t)) ∧ (∀ t u, f t = f u ↔ SameAngle 1 t u)
structure Geometry where
  Ω : Set Pt
  p : Field
  q : Field
  γ : ℝ → Pt
  ell : ℝ
  r₀ : ℝ
namespace Geometry
variable (g : Geometry)
def closed := closure g.Ω
def curve := {x ∈ g.closed | g.q x = 0}
def κ (y : ℝ) := mag (grad g.q (g.γ y))
def normal (y : ℝ) := (g.κ y)⁻¹ • grad g.q (g.γ y)
def tube (y r : ℝ) := g.γ y + r • g.normal y
def curvature (y : ℝ) := dot2 (deriv g.γ y) (deriv g.normal y)
def distCurve (x : Pt) := sInf ((fun a => mag (x-a)) '' g.curve)
def m : Field := fun x => g.p x + |g.q x|
def pull (u : Field) : Field := fun x => u (g.tube x.1 x.2)
def trace (u : Field) : Line := fun y => u (g.γ y)
def equal (u v : Field) := EqOn u v g.closed
def supNorm (u : Field) := supAbs g.closed u
def Size (u : Field) (B : ℝ) := Uniform g.closed u B
def Tubular := 0 < g.r₀ ∧ ∃ R : ℝ, g.r₀ < R ∧ (∀ y r : ℝ, |r| < R → g.tube y r ∈ g.Ω ∧ g.distCurve (g.tube y r) = |r| ∧ Real.sign (g.q (g.tube y r)) = Real.sign r ∧
      0 < 1 + g.curvature y * r ∧ ∀ t, mag (g.tube y r - g.γ t) = |r| → SameAngle g.ell y t) ∧ ∀ x : Pt, g.distCurve x < R → ∃ y r : ℝ, |r| < R ∧ x = g.tube y r
def Admissible := IsOpen g.Ω ∧ IsConnected g.Ω ∧ Bornology.IsBounded g.Ω ∧ (∀ x ∈ frontier g.Ω, ∃ f, Defines g.Ω x f) ∧
  ContDiffOn ℝ ∞ g.p g.closed ∧ ContDiffOn ℝ ∞ g.q g.closed ∧ IsCompact g.curve ∧ g.curve ⊆ g.Ω ∧ g.curve = range g.γ ∧
  0 < g.ell ∧ ContDiff ℝ ∞ g.γ ∧ Function.Periodic g.γ g.ell ∧ (∀ y t, g.γ y = g.γ t ↔ SameAngle g.ell y t) ∧ (∀ y, mag (deriv g.γ y) = 1 ∧ 0 < g.κ y) ∧ g.Tubular
def Solution (h : ℝ) (u : Field) := 0 < h ∧ Classical g.Ω u ∧ Neumann g.Ω u ∧ ∀ x ∈ g.Ω, -(h^3)*lap u x + (u x - g.p x)^2 - g.q x ^ 2 = 0
def DiffusionSolution (ε : ℝ) (u : Field) := 0 < ε ∧ Classical g.Ω u ∧ Neumann g.Ω u ∧ ∀ x ∈ g.Ω, -(ε^2)*lap u x + (u x - g.p x)^2 - g.q x ^ 2 = 0
def Layer (h : ℝ) (u : Field) (B : ℝ) (M : ℕ) (θ : ℝ) := 0 < B ∧ 2 ≤ M ∧ θ ∈ Icc 0 1 ∧ (∀ j : ℕ, j ≤ M → ∀ y r : ℝ, |r| < g.r₀ →
    |iteratedDeriv j (fun t => (u-g.m) (g.tube t r)) y| ≤ B * h ^ (1-θ*j)) ∧ ∀ x ∈ g.closed, g.r₀ ≤ g.distCurve x → |u x - g.m x| ≤ |g.q x| / 2
def potential (h : ℝ) (u : Field) : Field := fun x => 2*(u x-g.p x)/h
def P (h : ℝ) (u v : Field) : Field := fun x => -(h^2)*lap v x + g.potential h u x * v x
def physicalLinearization (h : ℝ) (u v : Field) : Field := fun x => h * g.P h u v x
def mass (v : Jet) := sqMass g.Ω v.1
def Q (h : ℝ) (u : Field) := form g.Ω (h^2) (g.potential h u)
def SemiStable (h : ℝ) (u : Field) := ∀ v, HOne g.Ω v → 0 ≤ g.Q h u v
def BelowLevel (h : ℝ) (u : Field) := Below (HOne g.Ω) g.mass (g.Q h u)
def Index (h : ℝ) (u : Field) (n : ℕ) := Count ℝ (g.BelowLevel h u 0) n
def Mode (h : ℝ) (u : Field) (a : ℝ) (v : Field) := Classical g.Ω v ∧ Neumann g.Ω v ∧ MemLp v 2 (volume.restrict g.Ω) ∧ 0 < sqMass g.Ω v ∧ ∀ x ∈ g.Ω, g.P h u v x = a * v x
def Nullity (h : ℝ) (u : Field) (n : ℕ) := Count ℝ (g.Mode h u 0) n
def eigenvalue (h : ℝ) (u : Field) := level (HOne g.Ω) g.mass (g.Q h u)
def Spectrum (h : ℝ) (u : Field) := Ordered (HOne g.Ω) g.mass (g.Q h u) (g.Mode h u) (g.eigenvalue h u)
def deficit (A : ℝ → Field) (h : ℝ) (u : Field) : Field := fun x => (A h x - u x)/h
def recover (A : ℝ → Field) (h : ℝ) (w : Field) : Field := A h - h • w
def Bh (A : ℝ → Field) (h : ℝ) : Field := fun x => (A h x - g.p x)/h
def residual (A : ℝ → Field) (h : ℝ) (w : Field) : Field := fun x => -(h^2) * lap w x + 2 * g.Bh A h x * w x - w x ^ 2
def DeficitSolution (A : ℝ → Field) (h : ℝ) (w : Field) := 0 < h ∧ Classical g.Ω w ∧ Neumann g.Ω w ∧ ∀ x ∈ g.Ω, g.residual A h w x = 0
def B₀ (V : Line) (y s : ℝ) := twoThirds (g.κ y) * V (third (g.κ y) * s)
def Bmax (c : Cells) := c.B₂ * sSup (range fun y => twoThirds (g.κ y))
def UpperExpansion (c : Cells) (A : ℝ → Field) := ∃ f : ℕ → Field, f 0 = (fun x => g.B₀ c.upper x.1 x.2) ∧ (∀ l, ContDiff ℝ ∞ (f l) ∧ ∀ y s, f l (y+g.ell,s) = f l (y,s)) ∧
    (∀ l i j, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ y s : ℝ, |mixed (f l) i j (y,s)| ≤ C * (1+|s|)^N) ∧ ∀ l i j : ℕ, ∀ b : ℝ, 0 < b → Estimate fun C h =>
      ∀ y s : ℝ, |s| ≤ 1 / Real.sqrt h → Real.exp (-b * |s|) * |mixed (fun z => g.Bh A h (g.tube z.1 (h*z.2)) - ∑ m ∈ Finset.range (l+1), h^m * f m z) i j (y,s)| ≤ C * h^(l+1)
def Upper (c : Cells) (A : ℝ → Field) := (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => g.Solution h (A h) ∧ ContDiffOn ℝ ∞ (A h) g.closed ∧
    g.SemiStable h (A h) ∧ g.Size (A h - g.m) (C*h) ∧ (∀ x ∈ g.closed, a*(1 + |g.q x|/h) ≤ g.Bh A h x ∧ g.Bh A h x ≤ C*(1 + |g.q x|/h)) ∧
    (∀ u, g.Solution h u → g.Spectrum h u ∧ (g.SemiStable h u ↔ g.equal u (A h)) ∧ (g.equal u (A h) ∨ ∀ x ∈ g.closed, 0 < deficit A h u x)) ∧
    (∀ w, g.DeficitSolution A h w ↔ g.Solution h (recover A h w))) ∧ (∀ M : ℕ, 2 ≤ M → Estimate fun C h => g.Layer h (A h) C M 1) ∧ g.UpperExpansion c A
def BoundedLayer (A : ℝ → Field) (B h : ℝ) (u : Field) := g.Solution h u ∧ g.Size (deficit A h u) B
def Localization (c : Cells) (A : ℝ → Field) := (∃ a : ℝ, 0 < a ∧ Small fun h => ∀ u, g.Solution h u → ¬ g.equal u (A h) → a ≤ g.supNorm (deficit A h u)) ∧
  ∀ B : ℝ, 0 < B → (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => ∀ u, g.BoundedLayer A B h u → ∀ x ∈ g.closed, deficit A h u x ≤ C * Real.exp (-a * g.distCurve x / h)) ∧
    (∀ M : ℕ, 2 ≤ M → Estimate fun C h => ∀ u, g.BoundedLayer A B h u → g.Layer h u C M 1) ∧ ∀ ε : ℝ, 0 < ε → Small fun h => ∀ u, g.BoundedLayer A B h u → g.supNorm (deficit A h u) ≤ g.Bmax c + ε
def Far (A : ℝ → Field) (a C h : ℝ) (u : Field) := a ≤ g.supNorm (A h-u) ∧ g.supNorm (A h-u) ≤ C ∧ (∀ x ∈ g.closed, (∀ y ∈ g.closed, deficit A h u y ≤ deficit A h u x) →
    a ≤ g.distCurve x ∧ u x ≤ g.p x - a) ∧ h * g.eigenvalue h u 1 ≤ -a ∧ a*h^3 ≤ ∫ x in {x ∈ g.Ω | a ≤ g.distCurve x}, (A h x - u x)^3
def CloseOrExterior (ε r : ℝ) (u : Field) := g.Size (u-g.m) ε ∨ (∀ x ∈ g.closed, r ≤ g.distCurve x → g.p x ≤ u x)
def Automatic (c : Cells) (A : ℝ → Field) := ∀ B : ℝ, g.Bmax c < B → (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => ∀ u, g.Solution h u →
      g.supNorm (deficit A h u) < B ∨ g.Far A a C h u) ∧ (∃ ε r : ℝ, 0 < ε ∧ r ∈ Ioo 0 g.r₀ ∧ (Small fun h => ∀ u, g.Solution h u → g.CloseOrExterior ε r u →
        g.supNorm (deficit A h u) < B) ∧ ∀ M : ℕ, 2 ≤ M → Estimate fun C h => ∀ u, g.Solution h u → g.CloseOrExterior ε r u → g.Layer h u C M 1) ∧
    ∀ (h : ℕ → ℝ) (u : ℕ → Field), Tendsto h atTop (𝓝[>] 0) → (∀ᶠ n in atTop, g.Solution (h n) (u n)) → (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε < h n * g.eigenvalue (h n) (u n) 1) →
      (∀ᶠ n in atTop, g.supNorm (deficit A (h n) (u n)) < B) ∧ ∀ M : ℕ, 2 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, g.Layer (h n) (u n) C M 1
end Geometry
end Tangential

namespace Tangential  -- Waves/Oscillation.lean
local instance GaussianCutoff._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance Geometry.G._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
def GaussianCutoff (ξ : Line) := ContDiff ℝ ∞ ξ ∧ (∀ x, 0 ≤ ξ x) ∧ tsupport ξ ⊆ Ioo (-2) 2 ∧ (∀ᶠ x in 𝓝 (0 : ℝ), ξ x = 1)
namespace Geometry
variable (g : Geometry)
def b (c : Cells) (y : ℝ) := Real.sqrt c.v₀ * third (g.κ y)
def G (c : Cells) (ξ : Line) (h : ℝ) (v : Field) (y : ℝ) := ∫ s : ℝ, ξ (Real.sqrt h * s) * Real.exp (-3 * (g.b c y)^2 * s^2 / 5) * v (g.tube y (h*s))
def dataPair (c : Cells) (ξ : Line) (h : ℝ) (v : Field) (y : ℝ) : Pt := (g.G c ξ h v y, h * deriv (g.G c ξ h v) y)
def TraceCount (c : Cells) (ξ : Line) (h : ℝ) (i : ℕ) (v : Field) := let f := g.G c ξ h v
  Function.Periodic f g.ell ∧ ContDiff ℝ 1 f ∧ (∀ y, g.dataPair c ξ h v y ≠ 0 ∧ (f y = 0 → deriv f y ≠ 0)) ∧ Exactly {y ∈ Ico 0 g.ell | f y = 0} (2 * (i / 2))
def Window (c : Cells) (A : ℝ → Field) (ξ : Line) (δ C h : ℝ) (u : Field) := let l := g.eigenvalue h u
  g.Spectrum h u ∧ (∀ i : ℕ, 1 ≤ i → |l i| ≤ δ → (∀ v, g.Mode h u (l i) v → g.TraceCount c ξ h i v) ∧
    ¬ Directions ℝ (g.Mode h u (l i)) 3 ∧ Real.exp (-C/h) ≤ l (i+2) - l i) ∧ (¬ g.equal u (A h) → ∃ i : ℕ, 1 ≤ i ∧ |l i| ≤ δ)
def TwoSolutionBound (c : Cells) (A : ℝ → Field) (ξ : Line) (B C h : ℝ) := ∀ u v, g.BoundedLayer A B h u → g.BoundedLayer A B h v → let w := deficit A h u - deficit A h v
    ∀ y : ℝ, l2Norm g.Ω w ≤ Real.exp (C/h) * mag (g.dataPair c ξ h w y)
def Oscillation (c : Cells) (A : ℝ → Field) := ∀ ξ : Line, GaussianCutoff ξ → ∀ B : ℝ, 0 < B → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Small fun h =>
      2 * Real.sqrt h < g.r₀ ∧ (∀ u, g.BoundedLayer A B h u → g.Window c A ξ δ C h u) ∧ g.TwoSolutionBound c A ξ B C h
end Geometry
end Tangential

namespace Tangential  -- Waves/Twists.lean
local instance TwistEquation._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev CField := Pt → ℂ
abbrev CJet := CField × CField × CField
def splitJet (f : ℂ → ℝ) (v : CJet) : Jet := (f ∘ v.1, f ∘ v.2.1, f ∘ v.2.2)
def reJet := splitJet Complex.re
def imJet := splitJet Complex.im
def multiplier (β : ℝ) : ℂ := Complex.exp ((tau * β : ℝ) * Complex.I)
def Twisted (T β : ℝ) (v : CField) := ∀ s z : ℝ, v (s,z+T) = multiplier β * v (s,z)
def TwistDomain (T β : ℝ) (v : CJet) := 0 < T ∧ Twisted T β v.1 ∧ Twisted T β v.2.1 ∧ Twisted T β v.2.2 ∧
  WeakJet univ (reJet v) ∧ WeakJet univ (imJet v) ∧ Confined (slab T) (reJet v) ∧ Confined (slab T) (imJet v)
def twistMass (T : ℝ) (v : CJet) := sqMass (slab T) (reJet v).1 + sqMass (slab T) (imJet v).1
def twistQ (T : ℝ) (U : Field) (v : CJet) := cellQ (some T) U (reJet v) + cellQ (some T) U (imJet v)
def twistBelow (T β : ℝ) (U : Field) := Below (TwistDomain T β) (twistMass T) (twistQ T U)
def cdy (v : CField) (x : Pt) := deriv (fun t => v (x.1,t)) x.2
def cLap (v : CField) (x : Pt) := (lap (Complex.re ∘ v) x : ℂ) + Complex.I * lap (Complex.im ∘ v) x
def TwistEquation (T β : ℝ) (U : Field) (a : ℝ) (v : CField) := ContDiff ℝ 2 v ∧ Twisted T β v ∧ Twisted T β (cdy v) ∧
  MemLp v 2 (volume.restrict (slab T)) ∧ ∀ x, -cLap v x + (2*U x : ℝ) * v x = (a : ℂ) * v x
def TwistMode (T β : ℝ) (U : Field) (a : ℝ) (v : CField) := TwistEquation T β U a v ∧ v ≠ 0
def IntegerTwist (β : ℝ) := ∃ n : ℤ, β = n
def twistLevel (T β : ℝ) (U : Field) (i : ℕ) := sInf {a | Directions ℂ (twistBelow T β U a) i}
def TwistSpectrum (T β : ℝ) (U : Field) := let l := twistLevel T β U
  MonotoneOn l (Ici 1) ∧ Tendsto l atTop atTop ∧ (∀ i : ℕ, 1 ≤ i → ∃ v, TwistMode T β U (l i) v) ∧
  ∀ a : ℝ, (∃ d, Exactly {i : ℕ | 1 ≤ i ∧ l i < a} d ∧ Count ℂ (twistBelow T β U a) d) ∧ (∃ d, Exactly {i : ℕ | 1 ≤ i ∧ l i = a} d ∧ Count ℂ (TwistMode T β U a) d)
def EquivalentAt (f g : Line) (l : Filter ℝ) := (∀ᶠ x in l, g x ≠ 0) ∧ Tendsto (fun x => f x / g x) l (𝓝 1)
namespace Cells
variable (c : Cells)
def AllTwists := (∀ W, Pulse c.upper W → Count ℝ (Negative none (c.U W)) 1) ∧ ∀ W L, Wave c.upper W L → ∀ β : ℝ, let U := c.U W
    TwistSpectrum L β U ∧ (IntegerTwist β → Count ℂ (twistBelow L β U 0) 1 ∧ Count ℂ (TwistMode L β U 0) 1 ∧
      ∀ v, TwistEquation L β U 0 v ↔ ∃ a : ℂ, ∀ x, v x = a * dy W x) ∧ (¬ IntegerTwist β → Count ℂ (twistBelow L β U 0) 2 ∧ Count ℂ (TwistMode L β U 0) 0)
def Mz := sqMass univ (dy c.Q)
def CQ := (∫ t : ℝ, Real.exp (c.μ*t) * ∫ s : ℝ, c.Q (s,t)^2 * c.φplus s) / (2*c.μ)
def leadingBand (L β : ℝ) : ℝ := -(2 * c.μ^3 * c.CQ^2 / c.Mz) * ‖1 - multiplier β‖^2 * Real.exp (-c.μ * L)
def LongPeriod := 0 < c.CQ ∧ 0 < c.Mz ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ β : ℝ, ¬ IntegerTwist β → let e := twistLevel L β (c.U (c.W L)) 2
    c.leadingBand L β < 0 ∧ |e / c.leadingBand L β - 1| ≤ ε) ∧ EquivalentAt id (fun H => 2*c.μ^2*c.CQ^2*Real.exp (-c.μ*c.L H)) (𝓝[>] 0) ∧
  Tendsto (fun H => H * deriv c.L H) (𝓝[>] 0) (𝓝 (-1/c.μ)) ∧ EquivalentAt (fun H => c.jMax - c.j H) (fun H => H*c.L H/tau) (𝓝[>] 0) ∧
  EquivalentAt c.k (fun j => tau*c.μ / Real.log (1/(c.jMax-j))) (𝓝[<] c.jMax) ∧ EquivalentAt (deriv c.k)
    (fun j => -tau*c.μ / ((c.jMax-j) * Real.log (1/(c.jMax-j))^2)) (𝓝[<] c.jMax) ∧ ∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b
def CellTheory := c.Planar ∧ c.StressFamily ∧ c.FrequencyLaw ∧ c.AllTwists ∧ c.LongPeriod
end Cells
end Tangential

namespace Tangential  -- Waves/Phase.lean
local instance action._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance Geometry.φpath._proof_1 : Nat.AtLeastTwo (5 + 1) := Nat.instAtLeastTwoHAddOfNat 5
local instance Approximation.SmoothFamily._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
abbrev KPoint := ℝ × ℝ × ℝ
abbrev WPoint := ℝ × ℝ × ℝ × Pt
abbrev Speed := KPoint → ℝ
abbrev Profile := WPoint → ℝ
def action (Z : Pt) := dot2 Z Z / 2
def rot (Z : Pt) : Pt := (-Z.2,Z.1)
def polar (I α : ℝ) : Pt := Real.sqrt (2*I) • (Real.cos α, Real.sin α)
def kRange (I₀ : ℝ) : Set KPoint := {p | p.1 ∈ Icc 0 1 ∧ p.2.2 ∈ Icc 0 I₀}
def wRange (I₀ : ℝ) : Set WPoint := {p | p.1 ∈ Icc 0 1 ∧ action p.2.2.2 ≤ I₀}
def Cutoff (f : Line) (r R : ℝ) := ContDiff ℝ ∞ f ∧ (∀ x : ℝ, |x| ≤ r → f x = 1) ∧ tsupport f ⊆ Ioo (-R) R
def sDer (W : Profile) (p : WPoint) := deriv (fun s => W (p.1,p.2.1,s,p.2.2.2)) p.2.2.1
def angular (W : Profile) (p : WPoint) := fderiv ℝ W p (0,0,0,rot p.2.2.2)
def drift (h : ℝ) (K : Speed) (W : Profile) (p : WPoint) := let Z := p.2.2.2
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
def slopePath (ρ y : ℝ) := ((1-ρ) * (∫ v in (0 : ℝ)..g.ell, third (g.κ v)) / g.ell + ρ * third (g.κ y)) ^ 3
def jy (y I : ℝ) := I / fourThirds (g.κ y)
def K₀ (c : Cells) (y I : ℝ) := third (g.κ y) * c.k (g.jy y I)
def Kpath (c : Cells) (p : KPoint) := let κ := g.slopePath p.1 p.2.1
  third κ * c.k (p.2.2 / fourThirds κ)
def Wpath (c : Cells) (ρ y s α I : ℝ) := let κ := g.slopePath ρ y
  twoThirds κ * c.F (I / fourThirds κ) (third κ * s,α)
def φpath (c : Cells) (ρ y s : ℝ) := let κ := g.slopePath ρ y
  κ ^ (1/6 : ℝ) * c.φ (third κ * s)
def D₀ (c : Cells) (I : ℝ) := ∫ y in (0 : ℝ)..g.ell, g.K₀ c y I
def D (c : Cells) := c.kStar * ∫ y in (0 : ℝ)..g.ell, third (g.κ y)
def S (h y r : ℝ) := third (g.κ y) * r/h
def CutLift (w f : Field) := (∀ y r : ℝ, |r| < g.r₀ → w (g.tube y r) = f (y,r)) ∧ ∀ x ∈ g.closed, g.r₀ ≤ g.distCurve x → w x = 0
end Geometry
namespace Approximation
variable (p : Approximation)
def speed (h ρ y I : ℝ) := p.K h (ρ,y,I)
def freq (h y I : ℝ) := p.speed h 1 y I
def Dpath (g : Geometry) (h ρ I : ℝ) := ∫ y in (0 : ℝ)..g.ell, p.speed h ρ y I
def Dh (g : Geometry) (h I : ℝ) := p.Dpath g h 1 I
def tPath (h ρ I y : ℝ) := (∫ v in (0 : ℝ)..y, p.speed h ρ v I)/h
def phase (h I y : ℝ) := p.tPath h 1 I y
def d (g : Geometry) (h : ℝ) (n : ℕ) := p.Dh g h 0 - tau*n*h
def χh (h s : ℝ) := p.χ (Real.sqrt h * s)
def metric (g : Geometry) (h : ℝ) (x : WPoint) := let s := x.2.2.1
  1 + x.1 * g.curvature x.2.1 * h * s * p.ξ₀ (Real.sqrt h * s)
def extendedB (g : Geometry) (c : Cells) (A : ℝ → Field) (h : ℝ) (x : WPoint) := let y := x.2.1
  let s := x.2.2.1
  let κ := g.slopePath x.1 y
  twoThirds κ * c.upper (third κ * s) + x.1 * p.ξ₀ (Real.sqrt h * s) * (g.Bh A h (g.tube y (h*s)) - g.B₀ c.upper y s)
def momentum (g : Geometry) (h : ℝ) (x : WPoint) := drift h (p.K h) (p.W h) x / p.metric g h x
def R (g : Geometry) (c : Cells) (A : ℝ → Field) (h : ℝ) (x : WPoint) := let a := p.metric g h
  let W := p.W h
  (-sDer (fun u => a u * sDer W u) x / a x - drift h (p.K h) (p.momentum g h) x / a x + 2*p.extendedB g c A h x * W x - W x ^ 2)
def flux (g : Geometry) (h : ℝ) (x : KPoint) := (∫ u in slab tau, let z : WPoint := (x.1,x.2.1,u.1,polar x.2.2 u.2)
    p.momentum g h z * angular (p.W h) z) / tau
def SmoothFamily (I₀ : ℝ) (g : Geometry) := Cutoff p.ξ₀ 1 2 ∧ Cutoff p.χ (1/3) (1/2) ∧ Small fun h => 2 * Real.sqrt h < g.r₀ ∧
    (∀ x ∈ kRange I₀, ContDiffAt ℝ ∞ (fun u : ℝ × KPoint => p.K u.1 u.2) (h,x) ∧ p.K h (x.1,x.2.1+g.ell,x.2.2) = p.K h x) ∧
    (∀ x ∈ wRange I₀, ContDiffAt ℝ ∞ (fun u : ℝ × WPoint => p.W u.1 u.2) (h,x) ∧ p.W h (x.1,x.2.1+g.ell,x.2.2) = p.W h x ∧ 0 < p.metric g h x)
def Expansions (g : Geometry) (c : Cells) (I₀ : ℝ) := ∃ (K : ℕ → Speed) (W : ℕ → Profile), (∀ x ∈ kRange I₀, K 0 x = g.Kpath c x) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y s α : ℝ, ∀ I ∈ Icc 0 I₀, W 0 (ρ,y,s,polar I α) = g.Wpath c ρ y s α I) ∧ (∀ i : ℕ, (∀ x ∈ kRange I₀, ContDiffAt ℝ ∞ (K i) x) ∧
      (∀ x ∈ wRange I₀, ContDiffAt ℝ ∞ (W i) x) ∧ (∀ b : ℝ, 0 < b → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ wRange I₀, Real.exp (b*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (W i) x‖ ≤ C)) ∧
    (∀ n m : ℕ, Estimate fun C h => ∀ x ∈ kRange I₀, ‖iteratedFDeriv ℝ m (fun z => p.K h z - ∑ i ∈ Finset.range (n+1), h^i * K i z) x‖ ≤ C*h^(n+1)) ∧
    (∀ n m : ℕ, ∀ b : ℝ, 0 < b → Estimate fun C h => ∀ x ∈ wRange I₀, Real.exp (b*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (fun z => p.W h z - ∑ i ∈ Finset.range (n+1), h^i * W i z) x‖ ≤ C*h^(n+1)) ∧
    (Small fun h => (∀ y : ℝ, ∀ I ∈ Icc 0 I₀, p.speed h 0 y I = K 0 (0,y,I)) ∧ ∀ y s : ℝ, ∀ Z : Pt, action Z ≤ I₀ → p.W h (0,y,s,Z) = W 0 (0,y,s,Z)) ∧
    (∀ m : ℕ, Estimate fun C h => ∀ x ∈ kRange I₀, ‖iteratedFDeriv ℝ m (fun z => deriv (fun t => p.K t z) h) x‖ ≤ C) ∧
    (∀ i : ℕ, 1 ≤ i → ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ I ∈ Icc 0 I₀, (∫ x in slab tau, W i (ρ,y,x.1,polar I x.2) * g.φpath c ρ y x.1 * Real.sin x.2) = 0)
def ApproximatePDE (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) := (∀ m : ℕ, ∀ b : ℝ, 0 < b → Flat fun e h => ∀ x ∈ wRange I₀,
    Real.exp (b*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (p.R g c A h) x‖ ≤ e) ∧ ∃ Jext : ℝ → Speed, (Small fun h => ∀ x ∈ kRange I₀, ContDiffAt ℝ ∞ (Jext h) x ∧
      Jext h x = p.flux g h x) ∧ ∀ m : ℕ, Flat fun e h => ∀ x ∈ kRange I₀, ‖iteratedFDeriv ℝ m (fun z : KPoint => Jext h z - z.2.2) x‖ ≤ e
def Reference (g : Geometry) (c : Cells) (A : ℝ → Field) := (Small fun h => ContDiffOn ℝ ∞ (p.ref h) g.closed ∧ Neumann g.Ω (p.ref h) ∧
    g.CutLift (p.ref h) (fun x => p.χh h (x.2/h) * p.W h (1,x.1,x.2/h,0))) ∧ (Flat fun e h => Uniform g.Ω (g.residual A h (p.ref h)) e) ∧
  Estimate fun C h => ∀ y r : ℝ, |r| < g.r₀ → |p.ref h (g.tube y r) - twoThirds (g.κ y) * c.w₀ (g.S h y r)| ≤ C*h
def FrequencyControl (g : Geometry) (c : Cells) (I₀ : ℝ) := (∀ m : ℕ, Estimate fun C h => ∀ y : ℝ, ∀ I ∈ Icc 0 I₀,
    ‖iteratedFDeriv ℝ m (fun z : Pt => p.freq h z.1 z.2 - g.K₀ c z.1 z.2) (y,I)‖ ≤ C*h) ∧ ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
    ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ I ∈ Icc 0 I₀, deriv (p.Dpath g h ρ) I ∈ Icc (-C*g.ell) (-a*g.ell) ∧ ∀ y : ℝ, p.speed h ρ y I ∈ Icc a C ∧ deriv (p.speed h ρ y) I ∈ Icc (-C) (-a)
def Realization (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) := p.SmoothFamily I₀ g ∧ p.Expansions g c I₀ ∧ p.ApproximatePDE g c A I₀ ∧ p.Reference g c A ∧ p.FrequencyControl g c I₀
end Approximation
end Tangential

namespace Tangential  -- Waves/Quantization.lean
open _root_.Tangential.Geometry
local instance H2size._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance Waves.energy._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
abbrev CircleFamily := ℝ → ℕ → ℝ → ℝ → Field
structure Waves where
  p : Approximation
  trial : CircleFamily
  w : CircleFamily
def phaseDeriv (f : ℝ → Field) (δ : ℝ) : Field := fun x => deriv (fun t => f t x) δ
def phaseJet (f : ℝ → Field) (i : ℕ) (δ : ℝ) : Field := fun x => iteratedDeriv i (fun t => f t x) δ
def H2size (S : Set Pt) (u : Field) := Real.sqrt (sqMass S u + sqMass S (dx u) + sqMass S (dy u) + sqMass S (dx (dx u)) + 2*sqMass S (dx (dy u)) + sqMass S (dy (dy u)))
def Maxima (f : Line) (L : ℝ) (n : ℕ) := Exactly {y ∈ Ico 0 L | IsLocalMax f y} n
def Minima (f : Line) (L : ℝ) (n : ℕ) := Exactly {y ∈ Ico 0 L | IsLocalMin f y} n
namespace Waves
variable (b : Waves) (g : Geometry) (c : Cells) (A : ℝ → Field)
def Admitted (I₀ P h : ℝ) (n : ℕ) := 1 ≤ n ∧ b.p.Dh g h I₀ ≤ tau*n*h ∧ tau*n*h ≤ b.p.Dh g h (h^P)
def Root (I₀ P h : ℝ) (n : ℕ) (I : ℝ) := 1 ≤ n ∧ I ∈ Icc (h^P) I₀ ∧ b.p.Dh g h I = tau*n*h
def Quantization (I₀ P : ℝ) := ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => h^P ≤ I₀ ∧ (∀ I ∈ Icc 0 I₀, deriv (b.p.Dh g h) I ≤ -a) ∧
    ∀ n, (b.Admitted g I₀ P h n ↔ ∃! I : ℝ, b.Root g I₀ P h n I) ∧ (∀ I, b.Root g I₀ P h n I → b.Admitted g I₀ P h n ∧ a*I ≤ b.p.d g h n ∧ b.p.d g h n ≤ C*I)
def u (h : ℝ) (n : ℕ) (I δ : ℝ) := recover A h (b.w h n I δ)
def energy (h : ℝ) (n : ℕ) (I δ : ℝ) := let w := b.w h n I δ
  ∫ x in g.Ω, (h^2/2)*(dx w x ^ 2 + dy w x ^ 2) + g.Bh A h x * w x ^ 2 - w x ^ 3/3
def Critical (h : ℝ) (n : ℕ) (I δ : ℝ) := deriv (b.energy g A h n I) δ = 0
def theta (h I δ y : ℝ) := b.p.phase h I y + δ
def trialFormula (h I δ : ℝ) (z : Pt) := let s := z.2/h
  b.p.χh h s * b.p.W h (1,z.1,s,polar I (b.theta h I δ z.1))
def psi (h : ℝ) (n : ℕ) (I δ : ℝ) : Field := (Real.sqrt (2*I))⁻¹ • phaseDeriv (b.trial h n I) δ
def e (h : ℝ) (n : ℕ) (I δ : ℝ) : Field := let v := b.psi h n I δ
  (l2Norm g.Ω v)⁻¹ • v
def error (h : ℝ) (n : ℕ) (I δ : ℝ) := b.w h n I δ - b.trial h n I δ
def multiplierB (h : ℝ) (n : ℕ) (I δ : ℝ) := ∫ x in g.Ω, g.residual A h (b.w h n I δ) x * b.e g h n I δ x
def Circle (h : ℝ) (n : ℕ) (I : ℝ) := let E := b.energy g A h n I
  ContDiff ℝ ∞ E ∧ Function.Periodic E tau ∧ (∀ f ∈ ({b.w h n I, b.trial h n I} : Set (ℝ → Field)),
    ContDiffOn ℝ ∞ (fun z : ℝ × Pt => f z.1 z.2) (univ ×ˢ g.closed) ∧ ∀ δ : ℝ, g.equal (f (δ+tau)) (f δ) ∧ Neumann g.Ω (f δ)) ∧ ∀ δ : ℝ, let w := b.w h n I δ
    let e := b.e g h n I δ
    let B := b.multiplierB g A h n I δ
    let tangent := phaseDeriv (b.w h n I) δ
    let factor := ∫ x in g.Ω, e x * tangent x
    g.CutLift (b.trial h n I δ) (b.trialFormula h I δ) ∧ 0 < l2Norm g.Ω (b.psi h n I δ) ∧ EqOn (g.residual A h w) (B • e) g.Ω ∧
    (∫ x in g.Ω, b.error h n I δ x * e x) = 0 ∧ 0 < factor ∧ deriv E δ = B * factor ∧ (b.Critical g A h n I δ ↔ g.Solution h (b.u A h n I δ))
def Complement (I₀ P : ℝ) := (Small fun h => ∀ n I, b.Root g I₀ P h n I → b.Circle g A h n I) ∧
  ∀ i : ℕ, Flat fun e h => ∀ n I, b.Root g I₀ P h n I → ∀ δ : ℝ, H2size g.Ω (phaseJet (b.error h n I) i δ) + |iteratedDeriv i (b.multiplierB g A h n I) δ| ≤ e
def correction (h : ℝ) (n : ℕ) (I δ : ℝ) (z : Pt) := let S := g.S h z.1 z.2
  (b.w h n I δ - b.p.ref h) (g.tube z.1 z.2) - twoThirds (g.κ z.1) * (c.F (g.jy z.1 I) (S,b.theta h I δ z.1) - c.w₀ S)
def WaveEstimates (I₀ P : ℝ) := (Estimate fun C h => ∀ n I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ → ∀ y r : ℝ, |r| < g.r₀ →
      |b.correction g c h n I δ (y,r)| ≤ C*h*Real.sqrt I) ∧ (∀ R : ℝ, 0 < R → ∀ i j : ℕ, Estimate fun C h => ∀ n I, b.Root g I₀ P h n I →
    ∀ δ, b.Critical g A h n I δ → ∀ y r : ℝ, |r| ≤ R*h → h^(i+j) * |mixed (b.correction g c h n I δ) i j (y,r)| ≤ C*h*Real.sqrt I) ∧
  ∀ M : ℕ, 2 ≤ M → Estimate fun C h => ∀ n I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ → g.Layer h (b.u A h n I δ) C M 1
def phaseLevel (h : ℝ) (n : ℕ) (I δ : ℝ) := g.eigenvalue h (b.u A h n I δ) (2*n)
def width (a h I : ℝ) := a * |deriv (b.p.Dh g h) I| * min I (h^2/I)
def PhaseWindow (a h : ℝ) (n : ℕ) (I δ : ℝ) := let u := b.u A h n I δ
  let l := b.phaseLevel g A h n I δ
  let γ := b.width g a h I
  let H := iteratedDeriv 2 (b.energy g A h n I) δ
  0 < γ ∧ g.Spectrum h u ∧ Count ℝ (g.BelowLevel h u (-γ)) (2*n-1) ∧ l ∈ Icc (-γ) γ ∧ Count ℝ (g.Mode h u l) 1 ∧ (∀ i : ℕ, 1 ≤ i → g.eigenvalue h u i ∈ Icc (-γ) γ → i = 2*n) ∧
  Real.sign l = Real.sign H ∧ (l < 0 → g.Index h u (2*n) ∧ g.Nullity h u 0) ∧ (0 < l → g.Index h u (2*n-1) ∧ g.Nullity h u 0) ∧
  (l = 0 → g.Index h u (2*n-1) ∧ g.Nullity h u 1 ∧ ∀ v, g.Mode h u 0 v → ∃ b₀ : ℝ, g.equal v (b₀ • phaseDeriv (b.w h n I) δ))
def OppositePhases (h : ℝ) (n : ℕ) (I : ℝ) := ∃ δ₁ δ₂ : ℝ, b.Critical g A h n I δ₁ ∧ b.Critical g A h n I δ₂ ∧ g.Solution h (b.u A h n I δ₁) ∧ g.Solution h (b.u A h n I δ₂) ∧
    ¬ g.equal (b.u A h n I δ₁) (b.u A h n I δ₂) ∧ 0 ≤ b.phaseLevel g A h n I δ₁ ∧ b.phaseLevel g A h n I δ₂ ≤ 0
def ExactWaves (I₀ P : ℝ) := (∃ a : ℝ, 0 < a ∧ Small fun h => ∀ n I, b.Root g I₀ P h n I → b.OppositePhases g A h n I ∧ ∀ δ, b.Critical g A h n I δ →
      g.Solution h (b.u A h n I δ) ∧ g.DeficitSolution A h (b.w h n I δ) ∧ Maxima (g.trace (b.w h n I δ - b.p.ref h)) g.ell n ∧ Minima (g.trace (b.w h n I δ - b.p.ref h)) g.ell n ∧
      b.PhaseWindow g A a h n I δ ∧ ∀ n' I' δ', b.Root g I₀ P h n' I' → b.Critical g A h n' I' δ' → (g.equal (b.u A h n I δ) (b.u A h n' I' δ') ↔
          n = n' ∧ I = I' ∧ SameAngle tau δ δ')) ∧ Flat fun e h => ∀ n I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ → |b.phaseLevel g A h n I δ| ≤ e
def Curve (I₀ : ℝ) := ∀ P : ℝ, 0 < P → b.Quantization g I₀ P ∧ b.Complement g A I₀ P ∧ b.WaveEstimates g c A I₀ P ∧ b.ExactWaves g A I₀ P
def windings (h d₁ d₂ : ℝ) := {n : ℕ | 1 ≤ n ∧ b.p.d g h n ∈ Icc d₁ d₂}
def FixedBand (I₀ : ℝ) := ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ < d₂ → d₂ < d₀ → ∀ P : ℝ, 0 < P → (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => let N := b.windings g h d₁ d₂
      N.Finite ∧ |(N.ncard : ℝ) - (d₂-d₁)/(tau*h)| ≤ C ∧ ∀ n ∈ N, b.Admitted g I₀ P h n ∧ ∀ I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ → let u := b.u A h n I δ
          (∀ y, u (g.γ y) < g.p (g.γ y)) ∧ Maxima (g.trace (b.w h n I δ)) g.ell n ∧ (∃ y, a ≤ |deriv (g.trace (u-g.m)) y|) ∧
          ∃ i, g.Index h u i ∧ |(i : ℝ) - 2*n| ≤ C ∧ |g.D c / (Real.pi*h) - i - b.p.d g h n / (Real.pi*h)| ≤ C) ∧ ∀ B : ℝ, 0 < B → ∀ M : ℕ, 2 ≤ M → ∀ θ ∈ Ico (0 : ℝ) 1,
      Small fun h => ∀ n ∈ b.windings g h d₁ d₂, ∀ I, b.Root g I₀ P h n I → ∀ δ, b.Critical g A h n I δ → ¬ g.Layer h (b.u A h n I δ) B M θ
end Waves
end Tangential

namespace Tangential  -- Waves/Converse.lean
open _root_.Tangential.Geometry
local instance squarePair._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Pair := Line × Line
abbrev Coordinates := ℝ → Field → ℝ → Pt
def squarePair (X : Pair) := MemLp X.1 2 ∧ MemLp X.2 2
def sectionNorm (X : Pair) := Real.sqrt (∫ s, X.1 s ^ 2 + X.2 s ^ 2)
def sectionDistance (X Y : Pair) := sectionNorm (X-Y)
def omega (X Y : Pair) := ∫ s, X.1 s * Y.2 s - X.2 s * Y.1 s
namespace Approximation
variable (p : Approximation) (g : Geometry)
def u₁ (h : ℝ) (w : Field) (t s : ℝ) := p.χh h s * w (g.tube (h*t) (h*s))
def X (h : ℝ) (w : Field) (t : ℝ) : Pair := (p.u₁ g h w t, fun s => deriv (fun z => p.u₁ g h w z s) t / p.metric g h (1,h*t,s,0))
def sectionAt (h ρ y : ℝ) (Z : Pt) : Pair := (fun s => p.W h (ρ,y,s,Z), fun s => p.momentum g h (ρ,y,s,Z))
def column (h ρ y : ℝ) (Z v : Pt) : Pair := (fun s => deriv (fun t : ℝ => (p.sectionAt g h ρ y (Z+t • v)).1 s) 0, fun s => deriv (fun t : ℝ => (p.sectionAt g h ρ y (Z+t • v)).2 s) 0)
def SectionIdentity (I₀ : ℝ) := Flat fun e h => ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ Z : Pt, action Z ≤ I₀ → let E := p.column g h ρ y Z
    squarePair (E (1,0)) ∧ squarePair (E (0,1)) ∧ |omega (E (1,0)) (E (0,1)) + 1| ≤ e
def SectionTube (h I₁ ε : ℝ) (w : Field) := ∀ t : ℝ, ∃ Z : Pt, action Z ≤ I₁ ∧
    squarePair (p.X g h w t) ∧ squarePair (p.sectionAt g h 1 (h*t) Z) ∧ sectionDistance (p.X g h w t) (p.sectionAt g h 1 (h*t) Z) ≤ ε
def Orthogonal (h I₀ r : ℝ) (w : Field) (t : ℝ) (Z : Pt) := let R := p.X g h w t - p.sectionAt g h 1 (h*t) Z
  let E := p.column g h 1 (h*t) Z
  action Z < I₀ ∧ squarePair R ∧ sectionNorm R < r ∧ omega (E (1,0)) R = 0 ∧ omega (E (0,1)) R = 0
def Projected (h I₀ r : ℝ) (w : Field) (Z : ℝ → Pt) := ContDiff ℝ ∞ Z ∧ Function.Periodic Z (g.ell/h) ∧ ∀ t, p.Orthogonal g h I₀ r w t (Z t) ∧ ∀ z, p.Orthogonal g h I₀ r w t z → z = Z t
def DriftBound (h e : ℝ) (w : Field) (Z : ℝ → Pt) := ∀ t : ℝ, mag (deriv Z t - p.freq h (h*t) (action (Z t)) • rot (Z t)) ≤ e ∧ ∀ s : ℝ, |p.u₁ g h w t s - p.W h (1,h*t,s,Z t)| ≤ e
def DistanceToRef (A : ℝ → Field) (h : ℝ) (u : Field) := g.supNorm (deficit A h u - p.ref h)
def CloseSection (A : ℝ → Field) (I₁ B ε η h : ℝ) (u : Field) := (g.BoundedLayer A B h u ∧ p.SectionTube g h I₁ ε (deficit A h u)) ∨ (g.Solution h u ∧ p.DistanceToRef g A h u ≤ η)
def Captured (A : ℝ → Field) (I₀ I₁ B ε η r : ℝ) (Z : Coordinates) := (Small fun h => ∀ u, p.CloseSection g A I₁ B ε η h u →
    p.Projected g h I₀ r (deficit A h u) (Z h u)) ∧ Flat fun e h => ∀ u, p.CloseSection g A I₁ B ε η h u → p.DriftBound g h e (deficit A h u) (Z h u)
def Capture (A : ℝ → Field) (I₀ : ℝ) := ∀ I₁ ∈ Ioo 0 I₀, ∀ B : ℝ, 0 < B → ∃ ε η r : ℝ, 0 < ε ∧ 0 < η ∧ 0 < r ∧ ∃ Z : Coordinates, p.Captured g A I₀ I₁ B ε η r Z
end Approximation
namespace Waves
variable (b : Waves) (g : Geometry) (A : ℝ → Field)
def Represents (I₀ P h : ℝ) (u : Field) (n : ℕ) (I δ : ℝ) := b.Root g I₀ P h n I ∧ b.Critical g A h n I δ ∧ g.equal u (b.u A h n I δ)
def Recovered (I₀ P h : ℝ) (u : Field) (n : ℕ) (I δ : ℝ) := b.Represents g A I₀ P h u n I δ ∧ ∀ n' I' δ', b.Represents g A I₀ P h u n' I' δ' → n' = n ∧ I' = I ∧ SameAngle tau δ' δ
def Converse (I₀ : ℝ) := (∀ I₁ ∈ Ioo 0 I₀, ∀ B : ℝ, 0 < B → ∃ ε η r : ℝ, 0 < ε ∧ 0 < η ∧ 0 < r ∧ ∃ Z : Coordinates, b.p.Captured g A I₀ I₁ B ε η r Z ∧
      ∀ p : ℝ, 0 < p → Flat fun e h => ∀ u, b.p.CloseSection g A I₁ B ε η h u → h^p ≤ action (Z h u 0) → ∃ n I δ, b.Recovered g A I₀ (p+1) h u n I δ ∧ |I - action (Z h u 0)| ≤ e) ∧
  (∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧ ∀ μ : ℝ, 0 < μ → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h => ∀ u, g.Solution h u → let d := b.p.DistanceToRef g A h u
        d ∈ Icc (h^μ) ε → ∃ n I δ, b.Recovered g A I₀ (2*μ+2) h u n I δ ∧ I < r ∧ a*d^2 ≤ b.p.d g h n ∧ b.p.d g h n ≤ C*d^2)
end Waves
end Tangential

namespace Tangential  -- Waves/Selection.lean
open _root_.Tangential.Geometry
local instance Geometry.spacingFloor._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def LocalSmooth (V : ℕ → Field) (W : Field) := ContDiff ℝ ∞ W ∧ ∀ k : ℕ, ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
    ∀ x : Pt, mag x ≤ R → ContDiffAt ℝ k (V n) x ∧ ‖iteratedFDeriv ℝ k (V n - W) x‖ < ε
abbrev Steps := ℕ → ℝ
abbrev Solutions := ℕ → Field
namespace Geometry
variable (g : Geometry) (c : Cells) (A : ℝ → Field)
def Scaled (h : ℝ) (u : Field) (y : ℝ) : Field := let length := h / third (g.κ y)
  fun x => deficit A h u (g.tube (y + length*x.2) (length*x.1)) / twoThirds (g.κ y)
def SequenceBound (B : ℝ) (h : Steps) (u : Solutions) := Tendsto h atTop (𝓝[>] 0) ∧ (∀ᶠ n in atTop, g.BoundedLayer A B (h n) (u n))
def StressLimits (h : Steps) (u : Solutions) (H : Line) := ContDiff ℝ 1 H ∧ Function.Periodic H g.ell ∧ (∀ y, H y ∈ Icc 0 c.HStar) ∧
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : ℝ, ∀ yₙ : ℕ → ℝ, Tendsto yₙ atTop (𝓝 y) → let V := fun n => g.Scaled A (h (φ n)) (u (φ n)) (yₙ n)
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W, LocalSmooth (V ∘ ψ) W) ∧ ∀ W, LocalSmooth V W → (∀ z, c.stress W z = H y) ∧
      (H y ∈ Ioo 0 c.HStar → Translate W (c.WH (H y))) ∧ (H y = c.HStar → W = liftLine c.w₀) ∧ (H y = 0 → W = 0 ∨ Translate W c.Q)
def limitingI (H : Line) (y : ℝ) := fourThirds (g.κ y) * c.j (H y)
def limitingK (H : Line) (y : ℝ) := third (g.κ y) * c.k (c.j (H y))
def ComponentLaw (H : Line) := let I := g.limitingI c H
  (∀ y, 0 < H y → let C := connectedComponentIn {z | 0 < H z} y
    (∀ z ∈ C, I z = I y) ∧ C = connectedComponentIn {z | I y < g.J c z} y) ∧ (∀ y, H y = 0 → I y = g.J c y) ∧ (∀ y, I y < g.Imax c → ∀ z, I z = I y) ∧ ((∃ y, H y = c.HStar) → ∀ z, H z = c.HStar)
def CaptureCriterion (b : ℝ → Waves) (h : Steps) (u : Solutions) (H : Line) := ∀ y, g.limitingI c H y < g.Imax c → ∀ I₁ I₀ : ℝ, g.limitingI c H y < I₁ → I₁ < I₀ → I₀ < g.Imax c →
      (b I₀).p.Capture g A I₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (b I₀).p.SectionTube g (h n) I₁ ε (deficit A (h n) (u n))
def indexDensity (H : Line) := (∫ y in (0 : ℝ)..g.ell, g.limitingK c H y) / Real.pi
def CountLimits (h : Steps) (u : Solutions) (H : Line) := ∃ d r : ℕ → ℕ, (∀ᶠ n in atTop, g.Index (h n) (u n) (d n) ∧ g.Nullity (h n) (u n) (r n)) ∧
    Tendsto (fun n => h n * d n) atTop (𝓝 (g.indexDensity c H)) ∧ Tendsto (fun n => h n * r n) atTop (𝓝 0) ∧ (Tendsto (fun n => h n * d n) atTop (𝓝 0) → ∀ y, H y = 0)
def spacingFloor (H : Line) := -(c.μ / 2) * ∫ y in {y ∈ Ico 0 g.ell | H y = 0}, third (g.κ y)
def Spacing (h : Steps) (u : Solutions) (H : Line) := ∀ i : ℕ → ℕ, (∀ n, 1 ≤ i n) →
    Tendsto (fun n => g.eigenvalue (h n) (u n) (i n)) atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, let l := g.eigenvalue (h n) (u n)
      let gap := l (i n + 2) - l (i n)
      0 < gap ∧ g.spacingFloor c H - ε ≤ h n * Real.log gap
def Selection (b : ℝ → Waves) := ∀ B : ℝ, 0 < B → ∀ h u, g.SequenceBound A B h u → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : Line,
      g.StressLimits c A (h ∘ φ) (u ∘ φ) H ∧ g.ComponentLaw c H ∧ g.CaptureCriterion c A b (h ∘ φ) (u ∘ φ) H ∧ g.CountLimits c (h ∘ φ) (u ∘ φ) H ∧ g.Spacing c (h ∘ φ) (u ∘ φ) H
def RefinedSpacing := ∀ B : ℝ, 0 < B → ∀ h u, g.SequenceBound A B h u → ∀ H : Line, g.StressLimits c A h u H → g.Spacing c h u H
end Geometry
end Tangential

namespace Tangential  -- Waves/CurveSpectrum.lean
open _root_.Tangential.Geometry
local instance Geometry.Endpoint._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
namespace Geometry
variable (g : Geometry) (c : Cells)
def Dstar := g.D₀ c (g.Imax c)
def Endpoint := 0 < g.Imax c ∧ g.D₀ c 0 = g.D c ∧ (0 < g.Dstar c ↔ ∃ s t, g.κ s ≠ g.κ t) ∧ (∀ I ∈ Ico 0 (g.Imax c), deriv (g.D₀ c) I =
    ∫ y in (0 : ℝ)..g.ell, deriv c.k (g.jy y I) / g.κ y) ∧ Tendsto (g.D₀ c) (𝓝[<] (g.Imax c)) (𝓝 (g.Dstar c)) ∧ Tendsto (deriv (g.D₀ c)) (𝓝[<] (g.Imax c)) atBot ∧
  ((∀ y, g.J c y = g.Imax c → 0 < iteratedDeriv 2 (g.J c) y) → ∃ Y : Finset ℝ, (∀ y, y ∈ Y ↔ y ∈ Ico 0 g.ell ∧ g.J c y = g.Imax c) ∧
      let C := 2*Real.pi^2*c.μ * ∑ y ∈ Y, third (g.κ y) / Real.sqrt (iteratedDeriv 2 (g.J c) y / 2)
      let d := fun I => g.Imax c - I
      0 < C ∧ EquivalentAt (deriv (g.D₀ c)) (fun I => -C / (Real.sqrt (d I) * Real.log (1/d I)^2)) (𝓝[<] (g.Imax c)) ∧
      EquivalentAt (fun I => g.D₀ c I - g.Dstar c) (fun I => 2*C*Real.sqrt (d I) / Real.log (1/d I)^2) (𝓝[<] (g.Imax c)))
def LowerCorrection (F : Field) := ContDiff ℝ ∞ F ∧ (∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y s, |F (y,s)| ≤ C * (1+|s|)^N) ∧
  ∀ y s, -dy (dy F) (y,s) + 2*g.B₀ c.lower y s*F (y,s) = g.curvature y * deriv (g.B₀ c.lower y) s + g.κ y * dy (dy (g.pull g.q)) (y,0) * s^3 + lap g.p (g.γ y)
def FirstShift (p : Approximation) := ∃ F : Field, g.LowerCorrection c F ∧ (∀ f, g.LowerCorrection c f → f = F) ∧
    let shift₁ := ∫ y in (0 : ℝ)..g.ell, (∫ s : ℝ, F (y,s)*g.φpath c 1 y s ^ 2) / (c.kStar*third (g.κ y))
    Estimate fun C h => |p.Dh g h 0 - g.D c + h*shift₁| ≤ C*h^2
def FrozenKernel := ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ I ∈ Ico 0 (g.Imax c), ∀ α : ℝ, ∀ v : Field, let κ := g.slopePath ρ y
    let K := g.Kpath c (ρ,y,I)
    let W := fun x : Pt => g.Wpath c ρ y x.1 (K*x.2+α) I
    (BoundedField v ∧ ContDiff ℝ 2 v ∧ ∀ x, -lap v x + 2*(twoThirds κ * c.upper (third κ * x.1) - W x)*v x = 0) ↔ (if 0 < I then ∃ a : ℝ, ∀ x, v x =
        a * deriv (fun θ => g.Wpath c ρ y x.1 θ I) (K*x.2+α) else ∃ a b : ℝ, ∀ x, v x = g.φpath c ρ y x.1 * (a * Real.cos (K*x.2) + b * Real.sin (K*x.2)))
end Geometry
def gapScale (h I : ℝ) := I / (1 + I/h)^2
def CompressionGap (D : Jet → Prop) (m q : Jet → ℝ) (ortho : Jet → Prop) (n : ℕ) (γ : ℝ) := let D' := fun v => D v ∧ ortho v
  Count ℝ (Below D' m q (-γ)) (2*n-1) ∧ ¬ Directions ℝ (fun v => D' v ∧ 0 < m v ∧ q v ≤ γ*m v) (2*n)
def UnrestrictedGap (D : Jet → Prop) (m q : Jet → ℝ) (mode : ℝ → Field → Prop) (n : ℕ) (γ e : ℝ) := let l := level D m q
  Ordered D m q mode l ∧ Count ℝ (Below D m q (-γ)) (2*n-1) ∧ |l (2*n)| ≤ e ∧ |l (2*n)| ≤ γ ∧ Count ℝ (mode (l (2*n))) 1 ∧ ∀ i : ℕ, 1 ≤ i → |l i| ≤ γ → i = 2*n
namespace Approximation
variable (p : Approximation) (g : Geometry) (c : Cells) (A : ℝ → Field)
def Along (I₀ P h ρ : ℝ) (n : ℕ) (I : ℝ) := 1 ≤ n ∧ I ∈ Icc (h^P) I₀ ∧ p.Dpath g h ρ I = tau*n*h
def longPoint (h ρ I δ : ℝ) (x : Pt) : WPoint := (ρ,h*x.2,x.1,polar I (p.tPath h ρ I (h*x.2) + δ))
def longMetric (h ρ : ℝ) : Field := fun x => p.metric g h (ρ,h*x.2,x.1,0)
def longPotential (h ρ I δ : ℝ) : Field := fun x => let z := p.longPoint h ρ I δ x
  2 * (p.extendedB g c A h z - p.W h z)
def longPsi (h ρ I δ : ℝ) : Field := fun x => angular (p.W h) (p.longPoint h ρ I δ x) / Real.sqrt (2*I)
def longMass (h ρ : ℝ) (v : Jet) := ∫ x in slab (g.ell/h), p.longMetric g h ρ x * v.1 x ^ 2
def longQ (h ρ I δ : ℝ) (v : Jet) := let a := p.longMetric g h ρ
  let V := p.longPotential g c A h ρ I δ
  ∫ x in slab (g.ell/h), a x * (v.2.1 x ^ 2 + v.2.2 x ^ 2 / a x ^ 2 + V x * v.1 x ^ 2)
def longMode (h ρ I δ l : ℝ) (v : Field) := let a := p.longMetric g h ρ
  let V := p.longPotential g c A h ρ I δ
  v ≠ 0 ∧ Period v (g.ell/h) ∧ ContDiff ℝ 2 v ∧ MemLp v 2 (volume.restrict (slab (g.ell/h))) ∧ ∀ x, -dx (a * dx v) x / a x - dy (dy v / a) x / a x + V x * v x = l * v x
def CylinderGap (I₀ P : ℝ) := ∃ a : ℝ, 0 < a ∧ Flat fun e h => ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n I, p.Along g I₀ P h ρ n I → ∀ δ : ℝ, let D := CellForm (some (g.ell/h))
      let m := p.longMass g h ρ
      let q := p.longQ g c A h ρ I δ
      let ψ := p.longPsi h ρ I δ
      let orth := fun v : Jet => (∫ x in slab (g.ell/h), p.longMetric g h ρ x * v.1 x * ψ x) = 0
      let γ := a * gapScale h I
      0 < sqMass (slab (g.ell/h)) ψ ∧ CompressionGap D m q orth n γ ∧ UnrestrictedGap D m q (p.longMode g c A h ρ I δ) n γ e
end Approximation
namespace Waves
variable (b : Waves) (g : Geometry) (A : ℝ → Field)
def TransferGap (I₀ P : ℝ) := ∃ a : ℝ, 0 < a ∧ Flat fun e h => ∀ n I, b.Root g I₀ P h n I → ∀ δ : ℝ, let u := recover A h (b.trial h n I δ)
      let ψ := b.psi h n I δ
      let orth := fun v : Jet => (∫ x in g.Ω, v.1 x * ψ x) = 0
      let γ := a * gapScale h I
      0 < sqMass g.Ω ψ ∧ CompressionGap (HOne g.Ω) g.mass (g.Q h u) orth n γ ∧ UnrestrictedGap (HOne g.Ω) g.mass (g.Q h u) (g.Mode h u) n γ e
end Waves
end Tangential

namespace Tangential  -- Waves/Results.lean
def UpperTheory (g : Geometry) (c : Cells) (A : ℝ → Field) := g.Upper c A ∧ g.Localization c A ∧ g.Automatic c A
def Constructed (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) (b : Waves) := b.p.Realization g c A I₀ ∧ b.Curve g c A I₀ ∧ b.FixedBand g c A I₀
def RecoveredFamily (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) (b : Waves) := Constructed g c A I₀ b ∧ b.p.SectionIdentity g I₀ ∧ b.p.Capture g A I₀ ∧ b.Converse g A I₀
def DomainTheory (g : Geometry) (c : Cells) (A : ℝ → Field) (b : ℝ → Waves) := UpperTheory g c A ∧ g.Endpoint c ∧ g.FrozenKernel c ∧
  (∀ I₀ ∈ Ioo 0 (g.Imax c), RecoveredFamily g c A I₀ (b I₀) ∧ g.FirstShift c (b I₀).p ∧
    ∀ P : ℝ, 0 < P → (b I₀).p.CylinderGap g c A I₀ P ∧ (b I₀).TransferGap g A I₀ P) ∧ g.Selection c A b ∧ g.Oscillation c A ∧ g.RefinedSpacing c A
end Tangential

namespace Tangential  -- Waves/Normal.lean
local instance LineDomain._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance dilation._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance dilation._proof_2 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
local instance budget._proof_1 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
local instance budget._proof_8 : Nat.AtLeastTwo (5 + 1) := Nat.instAtLeastTwoHAddOfNat 5
local instance RankTest._proof_1 : type_of% (@Measure.instOuterMeasureClass ℝ MeasureSpace.toMeasurableSpace) := @Measure.instOuterMeasureClass ℝ MeasureSpace.toMeasurableSpace
abbrev LineJet := Line × Line
def LineDomain (S : Set ℝ) (u : LineJet) := MemLp u.1 2 (volume.restrict S) ∧ MemLp u.2 2 (volume.restrict S) ∧ IntegrableOn (fun s => |s| * u.1 s ^ 2) S ∧
  ∀ φ : Line, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S → (∫ x in S, u.2 x * φ x) = -(∫ x in S, u.1 x * deriv φ x)
def lineMass (S : Set ℝ) (u : LineJet) := ∫ s in S, u.1 s ^ 2
def lineQ (S : Set ℝ) (V : Line) (u : LineJet) := ∫ s in S, u.2 s ^ 2 + V s * u.1 s ^ 2
def cutPositive (f : Field) : Field := fun x => if 0 < x.1 then f x else 0
def ZeroNormalTrace (v : Jet) := WeakJet univ (cutPositive v.1, cutPositive v.2.1, cutPositive v.2.2)
def Gamma (f : Line) : Line := fun s => if s = 0 then -deriv (deriv f) 0 else -deriv f s/s
def CompletelyMonotone (f : Line) := ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), 0 ≤ Gamma^[n] f s
def crest (W : Field) : Line := fun s => W (s,0)
def crestK (W : Field) : Line := fun s => -dy (dy W) (s,0)
def Af (V f u : Line) : Line := fun s => -deriv (deriv u) s + (V s-2*f s)*u s
def dilation (f : Line) : Line := fun s => 3*f s/4 + s*deriv f s - 1/4
def WaveOrPulse (V : Line) (W : Field) := (∃ L, Wave V W L) ∨ (Pulse V W ∧ Centered W)
namespace Cells
variable (c : Cells)
def TraceGap := ∃ a : ℝ, 0 < a ∧ ∀ t U, Allowed t U → Matched U → ∀ v, CellForm t v → ZeroNormalTrace v → a*cellMass t v ≤ cellQ t U v
def V (s : ℝ) := 2 * c.upper (s / Real.sqrt c.v₀) / c.v₀
def normalized (W : Field) : Field := fun x => W (x.1 / Real.sqrt c.v₀, x.2 / Real.sqrt c.v₀) / c.v₀
def NormalizedDeficit (w : Field) := BoundedField w ∧ ContDiff ℝ 2 w ∧ ∀ x, 0 ≤ w x ∧ -lap w x + c.V x.1 * w x = w x ^ 2
def CrestMonotonicity := ∀ W, WaveOrPulse c.upper W → let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    (∀ s, 0 < k s) ∧ CompletelyMonotone (-Gamma c.V) ∧ CompletelyMonotone f ∧ CompletelyMonotone k ∧ CompletelyMonotone (Gamma f - k) ∧
    AntitoneOn (f := k/f) (Ici 0) ∧ AntitoneOn (fun s => -Af c.V f k s / k s) (Ici 0)
def DilationSigns := ∀ W, WaveOrPulse c.upper W → let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    let T := dilation f
    ∀ s : ℝ, 0 < s → deriv (T/k) s < 0 ∧ 0 < deriv (fun t => -Af c.V f T t / k t) s
def CrestGap := ∀ W, WaveOrPulse c.upper W → let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    ∃ a : ℝ, 0 < a ∧ ∀ u, LineDomain (Ioi 0) u → (∫ s in Ioi (0 : ℝ), k s * u.1 s) = 0 → a * lineMass (Ioi 0) u ≤ lineQ (Ioi 0) (fun s => c.V s - 2*f s) u
end Cells
def budget (t : ℝ) := (5/11) / Real.sqrt (1+10*t/9) + (t-11/5)/125 + 4 * (7/20-t) * Real.exp (-6*t)
def gaussian (t s : ℝ) := Real.exp (-t*s^2/2)
def Egauss (s : ℝ) := Real.exp (-3*s^2/5)
def eGauss (s : ℝ) := Egauss s / Real.sqrt (∫ t, Egauss t ^ 2)
def κCone : ℝ := 21/10
def StepRates (γ : Line) := ∃ breaks : Finset ℝ, ∀ t u : ℝ, 0 ≤ t → t ≤ u → (∀ b ∈ breaks, b ∉ Icc t u) → γ t = γ u
def RankTest (V g : Line) (γ ε : ℝ) := let q := lineQ univ (fun s => V s - 2*g s)
  γ ∈ Icc (1/20 : ℝ) (3/2) ∧ q (eGauss,deriv eGauss) ≤ 2*κCone*γ - κCone^2 - ε ∧ ∀ v, LineDomain univ v → (∀ᵐ s : ℝ, v.1 (-s) = v.1 s) →
    ε * lineMass univ v ≤ q v - γ^2*lineMass univ v + (γ+κCone)^2 * (∫ s, v.1 s * eGauss s)^2
def sectionData (D : Field) (z : ℝ) : Pt := (∫ s, D (s,z)*eGauss s, ∫ s, dy D (s,z)*eGauss s)
def average (w : Field) (z : ℝ) := ∫ s : ℝ, Real.sqrt ((6/5)/tau) * gaussian (6/5) s * w (s,z)
namespace Cells
variable (c : Cells)
def Mixture := ∀ w, c.NormalizedDeficit w → ∀ z : ℝ, ∃ η : Measure ℝ, IsFiniteMeasure η ∧ η (Iio 0) = 0 ∧ Integrable budget η ∧ (∀ s, w (s,z) = ∫ t, gaussian t s ∂η) ∧ (∫ t, budget t ∂η) ≤ 1
def Section (v : Line) := ∃ w, c.NormalizedDeficit w ∧ ∃ z, ∀ s, v s = w (s,z)
def RankBounds := (∀ t : ℝ, 0 ≤ t → 0 < budget t) ∧ ∃ ε : ℝ, 0 < ε ∧ (∃ γ, RankTest c.V 0 γ ε) ∧ (∃ γ : Line, StepRates γ ∧ ∀ t : ℝ, 0 ≤ t →
      RankTest c.V (fun s => gaussian t s / budget t) (γ t) ε) ∧ (∀ v, c.Section v → ∃ γ, RankTest c.V v γ ε) ∧ ∀ v u, c.Section v → c.Section u → ∃ γ, RankTest c.V (fun s => (v s + u s)/2) γ ε
def DifferenceField (w₁ w₂ : Field) (ν : ℝ) (D : Field) := ContDiff ℝ 2 D ∧ (∀ x, -lap D x + (c.V x.1 - w₁ x - w₂ x)*D x = 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, |D x| ≤ C * Real.exp (ν * |x.2|)
def TwoData := ∃ ν : ℝ, 0 < ν ∧ ∀ w₁ w₂, c.NormalizedDeficit w₁ → c.NormalizedDeficit w₂ → ∀ z : ℝ, (∀ D D', c.DifferenceField w₁ w₂ ν D → c.DifferenceField w₁ w₂ ν D' →
      sectionData D z = sectionData D' z → D = D') ∧ (average w₁ z = average w₂ z → deriv (average w₁) z = deriv (average w₂) z → w₁ = w₂)
def StressExhaustion (family : ℝ → Field) := ∀ W, PositiveCell c.upper W → W = liftLine c.w₀ ∨ Translate W c.Q ∨ ∃ H ∈ Ioo 0 c.HStar, Translate W (family H)
end Cells
end Tangential

namespace Tangential  -- Waves/Graph.lean
local instance GraphDomain._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance LinearStressPair._proof_1 : type_of% (@Measure.instOuterMeasureClass Pt MeasureSpace.toMeasurableSpace) := @Measure.instOuterMeasureClass Pt MeasureSpace.toMeasurableSpace
abbrev GraphJet := Jet × Field × Field × Field
def graphJet (v : Field) : GraphJet := ((v,dx v,dy v),dx (dx v),dx (dy v),dy (dy v))
def secondS (v : GraphJet) : Jet := (v.1.2.1,v.2.1,v.2.2.1)
def secondZ (v : GraphJet) : Jet := (v.1.2.2,v.2.2.1,v.2.2.2)
def GraphDomain (v : GraphJet) := (∀ j ∈ ({v.1, secondS v, secondZ v} : Set Jet),
    WeakJet univ j ∧ PeriodJet tau j ∧ SquareJet (slab tau) j) ∧ MemLp (fun x => x.1*v.1.1 x) 2 (volume.restrict (slab tau))
def graphNorm (v : GraphJet) := let N := l2Norm (slab tau)
  N v.1.1 + N v.1.2.1 + N v.1.2.2 + N v.2.1 + N v.2.2.1 + N v.2.2.2 + N (fun x => x.1*v.1.1 x)
def angleChange (W : Field) (L : ℝ) : Field := fun x => W (x.1,x.2*L/tau)
def periodResidualDerivative (V : Line) (F : Field) (L : ℝ) (v : GraphJet) (d : ℝ) : Field := fun x => -v.2.1 x - (tau/L)^2 * v.2.2.2 x + (2*V x.1-2*F x)*v.1.1 x + 2*(tau/L)^2*(d/L)*dy (dy F) x
def stressDerivative (V : Line) (F : Field) (L : ℝ) (v : GraphJet) (d : ℝ) :=
  (∫ x in slab tau, dx F x * v.1.2.1 x - (tau/L)^2 * dy F x * v.1.2.2 x + (2*V x.1*F x - F x ^ 2) * v.1.1 x + (tau/L)^2*(d/L)*dy F x ^ 2) / tau
def LinearStressPair (V : Line) (F : Field) (L : ℝ) (f : Field) (r : ℝ) (v : GraphJet) (d : ℝ) := GraphDomain v ∧ EvenZ v.1.1 ∧
  periodResidualDerivative V F L v d =ᵐ[volume.restrict (slab tau)] f ∧ stressDerivative V F L v d = r
def StressIso (V : Line) (F : Field) (L : ℝ) := ∃ C : ℝ, 0 < C ∧ (∀ v, GraphDomain v → EvenZ v.1.1 → ∀ d : ℝ, let f := periodResidualDerivative V F L v d
      let r := stressDerivative V F L v d
      MemLp f 2 (volume.restrict (slab tau)) ∧ l2Norm (slab tau) f + |r| ≤ C * (graphNorm v + |d|) ∧
      graphNorm v + |d| ≤ C * (l2Norm (slab tau) f + |r|)) ∧ ∀ f : Field, MemLp f 2 (volume.restrict (slab tau)) → Period f tau → EvenZ f →
    ∀ r : ℝ, ∃ v d, LinearStressPair V F L f r v d ∧ ∀ v' d', LinearStressPair V F L f r v' d' → v'.1.1 =ᵐ[volume.restrict (slab tau)] v.1.1 ∧ d' = d
def ZTrace (S : Set Pt) (v : Field) (t : ℝ) (f : Line) := MemLp f 2 ∧ Tendsto (fun e : ℝ => sqMass {x ∈ S | |x.2-t| < e} (v-liftLine f) / e) (𝓝[>] 0) (𝓝 0)
def kEnd (W : Field) (l : ℝ) : Line := fun s => dy (dy W) (s,l)
def StripTest (S : Set Pt) (v : Jet) := WeakJet S v ∧ Confined S v
def StripPairing (U : Field) (S : Set Pt) (v : Jet) (φ : Field) := ∫ x in S, v.2.1 x * dx φ x + v.2.2 x * dy φ x + 2 * U x * v.1 x * φ x
def CrestConstraint (W : Field) (S : Set Pt) (v : Jet) := ∃ f, ZTrace S v.1 0 f ∧ (∫ s, crestK W s * f s) = 0
def TroughConstraint (W : Field) (l : ℝ) (v : Jet) := ∃ f, ZTrace (slab l) v.1 l f ∧ (∫ s, kEnd W l s * f s) = 0
-- These two noncomputable definitions share Waves.Graph’s halfRegion matcher.
-- Omitting matcher code generation here keeps it separate from Waves.Analysis’s region matcher.
set_option bootstrap.genMatcherCode false in
def halfRegion : Option ℝ → Set Pt
  | none => {x | 0 < x.2}
  | some l => slab l
set_option bootstrap.genMatcherCode false in
def fluxTerm (W φ : Field) (d : ℝ) : Option ℝ → ℝ
  | none => 0
  | some l => d * ∫ s, kEnd W l s * φ (s,l)
namespace Cells
variable (c : Cells)
def ConvexKernel := ∀ W : Field, ∀ l : Option ℝ, ((l = none ∧ Pulse c.upper W ∧ Centered W) ∨ ∃ L, Wave c.upper W L ∧ l = some (L/2)) → let S := halfRegion l
    ∀ v, StripTest S v → (∀ᵐ x ∂volume.restrict S, v.1 (-x.1,x.2) = v.1 x) → CrestConstraint W S v →
      (∃ d : ℝ, ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → StripPairing (c.U W) S v φ = fluxTerm W φ d l) → v.1 =ᵐ[volume.restrict S] 0
def StressLinearization := (∀ W L, Wave c.upper W L → StressIso c.upper (angleChange W L) L) ∧ ∀ W, Pulse c.upper W → ∀ v, CellKernel none (c.U W) v ↔ ∃ a : ℝ, v = a • dy W
def TraceConstraints := ∀ W L, Wave c.upper W L → let l := L/2
    let S := slab l
    let q := form S 1 (fun x => 2*c.U W x)
    let D := fun v => StripTest S v ∧ CrestConstraint W S v ∧ TroughConstraint W l v
    D (dy W,dx (dy W),dy (dy W)) ∧ ∀ v, D v → 0 ≤ q v ∧ (q v = 0 ↔ ∃ a : ℝ, v.1 =ᵐ[volume.restrict S] a • dy W)
end Cells
end Tangential

namespace Tangential  -- Waves/Bifurcation.lean
local instance AnglePDE._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance Cells.LocalBranch._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
local instance Cells.LocalBranch._proof_4 : type_of% (PolynormableSpace.continuousSMul ℝ ℝ) := PolynormableSpace.continuousSMul ℝ ℝ
def AnglePDE (V : Line) (F : Field) (k : ℝ) := ContDiff ℝ 2 F ∧ Period F tau ∧ GraphDomain (graphJet F) ∧ ∀ x, -dx (dx F) x - k^2*dy (dy F) x + 2*V x.1*F x = F x ^ 2
def AngleSpectrum (V : Line) (F : Field) (k : ℝ) :=
  let q := fun v : Jet => ∫ x in slab tau, v.2.1 x ^ 2 + k^2 * v.2.2 x ^ 2 + (2*V x.1-2*F x) * v.1 x ^ 2
  Count ℝ (Below (CellForm (some tau)) (cellMass (some tau)) q 0) 1 ∧ (∀ v : Field, (ContDiff ℝ 2 v ∧ Period v tau ∧ MemLp v 2 (volume.restrict (slab tau)) ∧
    ∀ x, -dx (dx v) x - k^2 * dy (dy v) x + (2*V x.1-2*F x)*v x = 0) ↔ ∃ a : ℝ, v = a • dy F)
namespace Cells
variable (c : Cells)
def ZEquation (t : ℝ) (Z : Line) := ContDiff ℝ 2 Z ∧ MemLp Z 2 ∧ ∀ s, -deriv (deriv Z) s + (2*c.lower s + t*c.a)*Z s = c.φ s ^ 2
def q₀ := ∫ s, c.φ s ^ 3
def coupling (Z : Line) := ∫ s, Z s * c.φ s ^ 2
def cubic (Z₀ Z₄ : Line) := -c.coupling Z₀ - c.coupling Z₄/2
def amplitude (F : Field) := 2 * (∫ x in slab tau, (F x-c.w₀ x.1)*c.φ x.1*Real.cos x.2) / tau
def expansion (Z₀ Z₄ : Line) (a : ℝ) : Field := fun x => c.w₀ x.1 + a*c.φ x.1*Real.cos x.2 + a^2/2 * (Z₀ x.1 + Z₄ x.1 * Real.cos (2*x.2))
def LocalBranch := ∃ Z₀ Z₄ : Line, c.ZEquation 0 Z₀ ∧ c.ZEquation 4 Z₄ ∧ let g := c.cubic Z₀ Z₄
    0 < 29*c.q₀^2/(48*c.a) ∧ 29*c.q₀^2/(48*c.a) ≤ g ∧ ∃ (F : ℝ → Field) (ε C : ℝ), 0 < ε ∧ ε < c.kStar ∧ 0 < C ∧ F c.kStar = liftLine c.w₀ ∧
      Tendsto (fun k => graphNorm (graphJet (F k - liftLine c.w₀))) (𝓝[<] c.kStar) (𝓝 0) ∧ (∀ k ∈ Ioo (c.kStar-ε) c.kStar, let a := c.amplitude (F k)
        0 < a ∧ AnglePDE c.upper (F k) k ∧ (∀ x, 0 < F k x) ∧ EvenZ (F k) ∧ (∀ s, ∀ α ∈ Ioo 0 Real.pi, dy (F k) (s,α) < 0) ∧
        graphNorm (graphJet (F k - c.expansion Z₀ Z₄ a)) ≤ C*a^3 ∧ |k^2 - c.a + g*a^2| ≤ C*a^4 ∧ AngleSpectrum c.upper (F k) k) ∧ (∀ k G, AnglePDE c.upper G k → EvenZ G → Varies G →
        |k-c.kStar| + graphNorm (graphJet (G-liftLine c.w₀)) < ε → k < c.kStar ∧ (G = F k ∨ G = shift (F k) Real.pi)) ∧ let j := fun k => k * sqMass (slab tau) (dy (F k)) / tau
      j c.kStar = 0 ∧ HasDerivWithinAt j (-c.a/g) (Iic c.kStar) c.kStar
end Cells
end Tangential

namespace Tangential.Trials  -- Waves/Trials.lean
local instance D._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance Trial._proof_1 : Nat.AtLeastTwo (8 + 1) := Nat.instAtLeastTwoHAddOfNat 8
local instance SmallChart._proof_1 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
def strip : Set Pt := {x | 0 < x.1 ∧ x.2 ∈ Ioo 0 Real.pi}
def N (f : Field) := Real.sqrt (sqMass strip f / Real.pi)
def value (v : GraphJet) := v.1.1
def K (v : GraphJet) : Field := -v.2.2.2
def D (V : Line) (l : ℝ) (v : GraphJet) : Field := fun x => -v.2.1 x + 2*V x.1*value v x + l*K v x
def sup (v : Field) := supAbs univ v
def Trial (v : GraphJet) := GraphDomain v ∧ Continuous (value v) ∧ EvenZ (value v) ∧ (∀ s z, value v (-s,z) = value v (s,z)) ∧ ∀ x, 9 ≤ |x.1| → value v x = 0
def PolynomialTrial (n : ℕ) (F : ℝ → GraphJet) := ∃ u : Fin (n+1) → GraphJet, ∀ t : ℝ, F t = ∑ i, (t^i.val) • u i
def ScalarPolynomial (n : ℕ) (f : Line) := ∃ a : Fin (n+1) → ℝ, ∀ t, f t = ∑ i, t^i.val * a i
def trialPrime (F : ℝ → Field) (t : ℝ) : Field := fun x => deriv (fun r => F r x) t
def R₁ (V : Line) (X Y : ℝ → GraphJet) (l : Line) (t : ℝ) : Field := fun x => D V (l t) (X t) x - value (X t) x ^ 2 - t * value (Y t) x ^ 2
def R₂ (V : Line) (X Y : ℝ → GraphJet) (l : Line) (t : ℝ) : Field := fun x => D V (l t) (Y t) x - 2*value (X t) x * value (Y t) x
def normalLevel (V : Line) (X₀ : GraphJet) := level (LineDomain (Ioi 0)) (lineMass (Ioi 0)) (lineQ (Ioi 0) (fun s => 2*V s - 2*value X₀ (s,0)))
def trialLevel (V : Line) (k : ℝ) (U : GraphJet) := level (StripTest strip) (fun v => sqMass strip v.1)
    (fun v => ∫ x in strip, v.2.1 x ^ 2 + k^2 * v.2.2 x ^ 2 + (2*V x.1 - 2*value U x) * v.1 x ^ 2)
def SmallChart (V : Line) (X Y : ℝ → GraphJet) (l : Line) := let X₀ := value (X 0)
  let G := value (Y 0)
  PolynomialTrial 6 X ∧ PolynomialTrial 6 Y ∧ ScalarPolynomial 6 l ∧ (∀ s α, X₀ (s,α) = X₀ (s,0) ∧ G (s,α) = G (s,0)*Real.cos α) ∧ 2.73 < l 0 ∧ 2.6249 < l 0.193 ∧ l 0.195 < 2.6239 ∧
  2 < N X₀ ∧ 0.99 < N G ∧ N G < 1.01 ∧ -2.8 < normalLevel V (X 0) 1 ∧ 3.4 < normalLevel V (X 0) 2 ∧ ∀ t ∈ Icc (0 : ℝ) 0.2, Trial (X t) ∧ Trial (Y t) ∧
    Period (value (X t)) Real.pi ∧ shift (value (Y t)) Real.pi = -value (Y t) ∧ l t ∈ Ioo 2.62 2.75 ∧ |l t-l 0| < 0.13 ∧ deriv l t ∈ Ioo (-1) (-0.5) ∧
    sup (value (X t) - X₀) < 0.13 ∧ sup (value (X t)) < 3.4 ∧ sup (value (Y t)) < 1.81 ∧ N (K (X t)) < 0.08 ∧ N (K (Y t)-G) < 0.02 ∧
    sup (trialPrime (value ∘ X) t) < 1 ∧ sup (trialPrime (value ∘ Y) t) < 1 ∧ N (trialPrime (K ∘ X) t) < 1 ∧ N (trialPrime (K ∘ Y) t) < 1 ∧
    (∀ R ∈ ({R₁ V X Y l, R₂ V X Y l} : Set (ℝ → Field)), MemLp (R t) 2 (volume.restrict strip) ∧ MemLp (trialPrime R t) 2 (volume.restrict strip) ∧ N (R t) < 1/10^6 ∧ N (trialPrime R t) < 1/10^4)
def cut (i : Fin 25) : ℝ := (![1620,1613,1605,1595,1580,1560,1535,1500,1455,1400,1340,1260, 1160,1060,960,860,770,690,620,550,490,435,390,350,320] i : ℝ) / 1000
def margin (i : Fin 24) : ℝ := if i.val < 4 then 0.1 else if i.val < 8 then 0.2 else if i.val < 12 then 0.4 else 0.6
def Middle (V : Line) (X Y : ℝ → GraphJet) (U : Fin 24 → ℝ → GraphJet) := (∀ i : Fin 24, PolynomialTrial 3 (U i) ∧ ∀ k ∈ Icc (cut i.succ) (cut i.castSucc), let v := U i k
      let R := D V (k^2) v - (value v)^2
      Trial v ∧ sup (value v) < 5.5 ∧ 1/2 < N (value v) ∧ MemLp R 2 (volume.restrict strip) ∧ N R < margin i ^ 2/400 ∧ margin i < trialLevel V k v 2) ∧
  (∀ i j : Fin 24, i.val+1 = j.val → sup (value (U i (cut i.succ)) - value (U j (cut j.castSucc))) < 0.001) ∧
  sup (value (U 0 1.62) - (value (X 0.194) + (0.44 : ℝ) • value (Y 0.194))) < 0.005 ∧ ∀ s : ℝ, value (U 23 0.32) (s,Real.pi) = 0
def Bounds (V : Line) := ∃ (X Y : ℝ → GraphJet) (l : Line) (U : Fin 24 → ℝ → GraphJet), SmallChart V X Y l ∧ Middle V X Y U
end Tangential.Trials

namespace Tangential.Deformation  -- Waves/Deformation.lean
local instance reflect._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance planeD._proof_1 : type_of% (@Measure.instOuterMeasureClass Pt MeasureSpace.toMeasurableSpace) := @Measure.instOuterMeasureClass Pt MeasureSpace.toMeasurableSpace
local instance SpectralDeformation._proof_1 : type_of% (@Measure.instOuterMeasureClass ℝ MeasureSpace.toMeasurableSpace) := @Measure.instOuterMeasureClass ℝ MeasureSpace.toMeasurableSpace
local instance Growing._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
def proj (R u : Field) (z : ℝ) := ∫ s : ℝ, u (s,z) * R (s,z)
def reflect (R u : Field) : Field := fun x => 2 * proj R u x.2 * R x - u x
def unitLine (c : Cells) (f : Line) : Field := fun x => f (x.1 / Real.sqrt c.v₀) / Real.sqrt (Real.sqrt c.v₀)
def Direction (c : Cells) (W R : Field) := let w := c.normalized W
  ContDiff ℝ ∞ R ∧ (∀ x, 0 < R x) ∧ (∀ z, proj R R z = 1) ∧ (∀ i j : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ x, |mixed R i j x| ≤ C*Real.exp (-a*|x.1|)) ∧ (W = 0 → R = unitLine c c.φplus) ∧
  (W = liftLine c.w₀ → R = unitLine c c.φ) ∧ (Varies W → ∀ z : ℝ, ∃ a : ℝ, (∀ s, dy w (s,z) = a * R (s,z)) ∧ (a = 0 → ∃ b : ℝ, b ≠ 0 ∧ ∀ s, dy (dy w) (s,z) = b * R (s,z)))
def potential (c : Cells) (W : Field) : Field := fun x => c.V x.1 - 2*c.normalized W x
def frozenQ (c : Cells) (W : Field) := form univ 1 (potential c W)
def mean (η a b : ℝ) := (1+η)/2 * a + (1-η)/2 * b
abbrev Double := Jet × Jet
def planeD (R : Field) (w : Double) := CellForm none w.1 ∧ CellForm none w.2 ∧ w.2.1 =ᵐ[volume] reflect R w.1.1
def planeMass (w : Double) := sqMass univ w.1.1
def planeQ (c : Cells) (W : Field) (η : ℝ) (w : Double) := mean η (frozenQ c W w.1) (frozenQ c W w.2)
abbrev CDouble := CJet × CJet
def twistD (T β : ℝ) (R : Field) (w : CDouble) := TwistDomain T β w.1 ∧ TwistDomain T β w.2 ∧ (reJet w.2).1 =ᵐ[volume] reflect R (reJet w.1).1 ∧ (imJet w.2).1 =ᵐ[volume] reflect R (imJet w.1).1
def cMass (T : ℝ) (w : CDouble) := twistMass T w.1
def cQ (c : Cells) (W : Field) (T η : ℝ) (w : CDouble) := let U := fun x => potential c W x / 2
  mean η (twistQ T U w.1) (twistQ T U w.2)
def kernel {E : Type} [AddCommGroup E] (D : E → Prop) (m q : E → ℝ) (v : E) := D v ∧ 0 < m v ∧ ∀ u, D u → q (u+v) = q u + q v
def PlaneCounts (c : Cells) (W R : Field) (η : ℝ) := Count ℝ (Below (planeD R) planeMass (planeQ c W η) 0) 1 ∧ Count ℝ (kernel (planeD R) planeMass (planeQ c W η)) 1
def PeriodCounts (c : Cells) (W R : Field) (T η β : ℝ) := let D := twistD T β R
  let m := cMass T
  let q := cQ c W T η
  (IntegerTwist β → Count ℂ (Below D m q 0) 1 ∧ Count ℂ (kernel D m q) 1 ∧ ∀ v, kernel D m q v → ∃ a : ℂ,
      v.1.1 =ᵐ[volume.restrict (slab T)] fun x => a * (dy (c.normalized W) x : ℂ)) ∧ (¬ IntegerTwist β → Count ℂ (Below D m q 0) 2 ∧ Count ℂ (kernel D m q) 0)
def Gap (c : Cells) (W R : Field) (η a : ℝ) := (W = 0 → ¬ Directions ℝ (Below (planeD R) planeMass (planeQ c W η) a) 1) ∧
  (Pulse c.upper W → ¬ Directions ℝ (Below (planeD R) planeMass (planeQ c W η) a) 3) ∧ (∀ L, Least W L → ∀ β : ℝ, let T := Real.sqrt c.v₀ * L
    ¬ Directions ℂ (Below (twistD T β R) (cMass T) (cQ c W T η) a) 3)
def SpectralDeformation (c : Cells) := (∀ W, Matched (c.U W) → ∃ R, Direction c W R) ∧ (∃ a : ℝ, 0 < a ∧ ∀ W R, Matched (c.U W) → Direction c W R →
    ∀ v, CellForm none v → (∀ᵐ z : ℝ, proj R v.1 z = 0) → a * sqMass univ v.1 ≤ frozenQ c W v) ∧ (∀ W R, Matched (c.U W) → Direction c W R → ∀ η ∈ Icc (0 : ℝ) 1,
    (Pulse c.upper W → PlaneCounts c W R η) ∧ ∀ L, Least W L → ∀ β, PeriodCounts c W R (Real.sqrt c.v₀ * L) η β) ∧
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ W R, Matched (c.U W) → c.stress W 0 ≤ c.HStar-ε → Direction c W R → ∀ η ∈ Icc (0 : ℝ) 1, Gap c W R η a
def localForm (u : Jet) := ∀ T : ℝ, 0 < T → StripTest {x | |x.2| < T} u
def pairing (c : Cells) (W : Field) (u : Jet) (v : Field) (x : Pt) := u.2.1 x * dx v x + u.2.2 x * dy v x + potential c W x * u.1 x * v x
def WeakZero (c : Cells) (W R : Field) (η : ℝ) (v : Double) := localForm v.1 ∧ localForm v.2 ∧ v.2.1 =ᵐ[volume] reflect R v.1.1 ∧
  ¬ (v.1.1 =ᵐ[volume] 0) ∧ ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → let f := pairing c W v.1 φ
    let g := pairing c W v.2 (reflect R φ)
    Integrable f ∧ Integrable g ∧ mean η (∫ x, f x) (∫ x, g x) = 0
def localN (v : Field) (t : ℝ) := l2Norm {x | |x.2-t| < 1} v
def data (R v : Field) (η z : ℝ) : Pt := (proj R v z, deriv (proj R v) z - 2*η*proj (dy R) v z)
def oriented (R v : Field) (z : ℝ) : Pt := let a := proj (liftLine eGauss) R
  let d := data R v 1 z
  (a z * d.1, a z*d.2 + deriv a z * d.1)
def Avoids (x y : Pt) := ∀ t ∈ Icc (0 : ℝ) 1, (1-t) • x + t • y ≠ 0
def GrowthConclusion (R v : Field) (η σ : ℝ) := (∀ z, data R v η z ≠ 0) ∧ ¬ (∃ C : ℝ, 0 < C ∧ ∀ t, localN v t ≤ C * Real.exp (σ*t)) ∧ (η = 1 → ∀ z, Avoids (oriented R v z) (sectionData v z))
def Growing (c : Cells) := let m₂ := Real.sqrt (level (LineDomain univ) (lineMass univ) (lineQ univ c.V) 2)
  ∃ σ : Line, ContinuousOn σ (Icc 0 c.HStar) ∧ (∀ H ∈ Icc 0 c.HStar, 0 < σ H) ∧ c.μ / Real.sqrt c.v₀ < σ 0 ∧ σ 0 < min (3/2) m₂ ∧
    ∀ W R, Matched (c.U W) → Direction c W R → ∀ η ∈ Icc (0 : ℝ) 1, ∀ v, WeakZero c W R η v → let a := σ (c.stress W 0)
      (∃ C : ℝ, 0 < C ∧ ∀ t, localN v.1.1 t ≤ C*Real.exp (a*|t|)) → ∃ f : Field, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] v.1.1 ∧ GrowthConclusion R f η a
end Tangential.Deformation

namespace Tangential.Geometry  -- Waves/Physical.lean
open Deformation
local instance UnitSection._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance reflectedD._proof_1 : type_of% (@Measure.instOuterMeasureClass Pt MeasureSpace.toMeasurableSpace) := @Measure.instOuterMeasureClass Pt MeasureSpace.toMeasurableSpace
local instance rGaussian._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance rGaussian._proof_2 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
variable (g : Geometry)
def sectionPair (h : ℝ) (u R : Field) (y : ℝ) := ∫ s in {s : ℝ | |h*s| < g.r₀}, u (y,s) * R (y,s) / (1+g.curvature y*h*s)
def UnitSection (h : ℝ) (R : Field) := 2*Real.sqrt h < g.r₀ ∧ ContDiff ℝ ∞ R ∧ tsupport R ⊆ {z | |z.2| < 2 / Real.sqrt h} ∧ (∀ y s, R (y+g.ell,s) = R (y,s)) ∧ (∀ y, g.sectionPair h R R y = 1)
def Sections (c : Cells) (A : ℝ → Field) (h : Steps) (u R : Solutions) := (∀ᶠ n in atTop, g.UnitSection (h n) (R n)) ∧
  (∀ i j : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ y s, h n ^ i * |mixed (R n) i j (y,s)| ≤ C * Real.exp (-a*|s|)) ∧
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : ℝ, ∀ center : ℕ → ℝ, Tendsto center atTop (𝓝 y) → ∀ W, LocalSmooth (fun n => g.Scaled A (h (φ n)) (u (φ n)) (center n)) W → let b := g.b c y
    Matched (c.U W) ∧ ∃ r, Direction c W r ∧ LocalSmooth (fun n x => R (φ n) (center n + h (φ n)*x.2,x.1)) (fun x => Real.sqrt b * r (b*x.1,b*x.2))
def tubeField (h : ℝ) (v : Field) : Field := fun x => v (g.tube x.1 (h*x.2))
def projected (h : ℝ) (R v : Field) := g.sectionPair h (g.tubeField h v) R
def reflectedD (h : ℝ) (R : Field) (v : Double) := HOne g.Ω v.1 ∧ HOne g.Ω v.2 ∧ (∀ᵐ x ∂volume.restrict {x ∈ g.Ω | g.r₀ ≤ g.distCurve x}, v.2.1 x = -v.1.1 x) ∧
  ∀ᵐ z ∂volume.restrict {z : Pt | |h*z.2| < g.r₀}, g.tubeField h v.2.1 z = 2 * g.projected h R v.1.1 z.1 * R z - g.tubeField h v.1.1 z
def reflectedMass (η : ℝ) (v : Double) := mean η (g.mass v.1) (g.mass v.2)
def reflectedForm (h : ℝ) (u : Field) (η : ℝ) (v : Double) := mean η (g.Q h u v.1) (g.Q h u v.2)
def reflectedLevel (h : ℝ) (u R : Field) (η : ℝ) := level (g.reflectedD h R) (g.reflectedMass η) (g.reflectedForm h u η)
def reflectedMode (h : ℝ) (u R : Field) (η eigen : ℝ) (v : Double) := let q := fun x => g.reflectedForm h u η x - eigen * g.reflectedMass η x
  kernel (g.reflectedD h R) (g.reflectedMass η) q v
def pData (h : ℝ) (R v : Field) (η y : ℝ) : Pt := let q := g.projected h R v
  (q y,h * deriv q y - 2*η*h*g.projected h (dx R) v y)
def rGaussian (c : Cells) (ξ : Line) (h : ℝ) (R : Field) (y : ℝ) := ∫ s : ℝ, ξ (Real.sqrt h * s) * Real.exp (-3 * (g.b c y)^2 * s^2 / 5) * R (y,s)
def Marked (c : Cells) (ξ : Line) (h : ℝ) (R v : Field) (η : ℝ) := ∀ y, let a := g.rGaussian c ξ h R
    let p := g.pData h R v η y
    0 < a y ∧ p ≠ 0 ∧ (η = 1 → Avoids (a y * p.1,a y * p.2 + h * deriv a y * p.1) (g.dataPair c ξ h v y))
def SameLevel (c : Cells) (A : ℝ → Field) := ∀ B : ℝ, 0 < B → ∀ h u, g.SequenceBound A B h u →
    (∃ R, g.Sections c A h u R) ∧ ∀ R, g.Sections c A h u R → let l := fun n => g.reflectedLevel (h n) (u n) (R n)
      (∀ᶠ n in atTop, ∀ i : ℕ, 1 ≤ i → l n 1 i = g.eigenvalue (h n) (u n) i ∧ ContinuousOn (fun η => l n η i) (Icc 0 1)) ∧
      (∀ i : ℕ → ℕ, (∀ n, 1 ≤ i n) → Tendsto (fun n => l n 1 (i n)) atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ η ∈ Icc (0 : ℝ) 1, |l n η (i n)| < ε) ∧
      ∀ ξ, GaussianCutoff ξ → ∀ eigen : Steps, Tendsto eigen atTop (𝓝 0) → ∀ᶠ n in atTop, ∀ η ∈ Icc (0 : ℝ) 1, ∀ v,
          g.reflectedMode (h n) (u n) (R n) η (eigen n) v → ∃ f : Field, ContDiffOn ℝ ∞ f g.Ω ∧ f =ᵐ[volume.restrict g.Ω] v.1.1 ∧ g.Marked c ξ (h n) (R n) f η
end Tangential.Geometry
end

public section

namespace Tangential  -- Challenge.lean
open Set
/-- Theorem 1.1 and the spectral consequences on p. 20. -/
theorem planar_cells : ∃ c : Cells, c.Planar := by sorry
/-- Theorems 4.3 and 6.1 and Propositions 6.3–6.4 for the very same family. -/
theorem stress_period_and_twists : ∃ c : Cells, c.CellTheory := by sorry
/-- Theorem 7.4 including its three small-layer criteria. -/
theorem automatic_scale : ∃ c : Cells, c.Lines ∧ c.AmplitudeBound ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, UpperTheory g c A := by sorry
/-- Theorem 1.2 including the detuning-band consequences on p. 3. -/
theorem neumann_waves : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, UpperTheory g c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ b : Waves, Constructed g c A I₀ b := by sorry
/-- Theorem 1.3 for arbitrary bounded scaled deficits. -/
theorem gaussian_oscillation : ∃ c : Cells, c.Lines ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧ g.Oscillation c A := by sorry
/-- Proposition 10.1 and Theorem 10.2 on the very family of Theorem 1.2. -/
theorem converse_near_waves : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, UpperTheory g c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ b : Waves, RecoveredFamily g c A I₀ b := by sorry
/-- Theorem 11.1 and (12.1) with the same profile and capture data. -/
theorem stress_selection : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ (A : ℝ → Field) (b : ℝ → Waves),
      UpperTheory g c A ∧ (∀ I₀ ∈ Ioo 0 (g.Imax c), RecoveredFamily g c A I₀ (b I₀)) ∧ g.Selection c A b ∧ g.RefinedSpacing c A := by sorry
/-- Joint statement. In particular neither the existence of the upper state nor the global family of all matched cells is a premise of any principal result. -/
theorem critical_scale_tangential_waves : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ (A : ℝ → Field) (b : ℝ → Waves), DomainTheory g c A b := by sorry
end Tangential

namespace Tangential.Support  -- ChallengeSupport.lean
open Set MeasureTheory
/-- Choice of arclength and of a tube as in the introduction. -/
theorem arclength (Ω : Set Pt) (p q : Field) (data : Crossing Ω p q) : ∃ g : Geometry, g.Ω = Ω ∧ g.p = p ∧ g.q = q ∧ g.Admissible := by sorry
/-- (1.1) and (1.6), including the diffusion and spectral scales. -/
theorem scales (g : Geometry) (ε : ℝ) (positive : 0 < ε) : let h := hOf ε
    0 < h ∧ h^3 = ε^2 ∧ (∀ u, g.DiffusionSolution ε u ↔ g.Solution h u) ∧
      ∀ u v x, g.physicalLinearization h u v x = -(ε^2)*lap v x + 2*(u x - g.p x)*v x := by sorry
/-- Lemmas 2.1–2.2. -/
theorem line_states_and_reduction : ∃ c : Cells, c.Lines ∧ c.Reduction := by sorry
/-- Propositions 2.3–2.4. -/
theorem uniform_cell_bounds : ∃ c : Cells, c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧ Cells.TraceGap := by sorry
/-- Proposition 2.5, (2.6)–(2.9). -/
theorem local_branch : ∃ c : Cells, c.Lines ∧ c.LocalBranch := by sorry
/-- Lemma 3.2. -/
theorem normal_monotonicity : ∃ c : Cells, c.Lines ∧ c.CrestMonotonicity := by sorry
/-- Lemma 3.3. Includes the obligation addressed by Appendix A. -/
theorem crest_signs : ∃ c : Cells, c.Lines ∧ c.DilationSigns := by sorry
/-- Proposition 3.4. -/
theorem crest_coercivity : ∃ c : Cells, c.Lines ∧ c.CrestGap := by sorry
/-- Lemma 4.1 and Proposition 4.2. -/
theorem stress_linearization : ∃ c : Cells, c.Lines ∧ c.ConvexKernel ∧ c.StressLinearization := by sorry
/-- Theorem 4.3, with stress as the independent variable. -/
theorem continuation : ∃ (c : Cells) (family : ℝ → Field), c.Lines ∧ c.Reduction ∧ c.ByStress family := by sorry
/-- Lemma 4.4. -/
theorem end_constraints : ∃ c : Cells, c.Lines ∧ c.TraceConstraints := by sorry
/-- Lemma 5.1. -/
theorem normal_mixtures : ∃ c : Cells, c.Lines ∧ c.Mixture := by sorry
/-- Lemma 5.2. Includes the uniform inequalities addressed by Appendix B. -/
theorem rank_one_inequalities : ∃ c : Cells, c.Lines ∧ c.RankBounds := by sorry
/-- Proposition 5.3. -/
theorem two_scalar_data : ∃ c : Cells, c.Lines ∧ c.TwoData := by sorry
/-- Proposition 5.4, before changing parameters from stress to period. -/
theorem exhaustion : ∃ (c : Cells) (family : ℝ → Field), c.Lines ∧ c.ByStress family ∧ c.StressExhaustion family := by sorry
/-- Lemma 6.2, including the closed intervals of Appendix C. -/
theorem trial_inequalities : ∃ c : Cells, c.Lines ∧ Trials.Bounds c.upper := by sorry
/-- Theorem 6.1 and the frequency coordinate (1.5). -/
theorem period_law : ∃ c : Cells, c.Lines ∧ c.StressFamily ∧ c.FrequencyLaw := by sorry
/-- Propositions 6.3 and 6.4, with the same constants in both limits. -/
theorem all_twists_and_tail : ∃ c : Cells, c.Lines ∧ c.StressFamily ∧ c.FrequencyLaw ∧ c.AllTwists ∧ c.LongPeriod := by sorry
/-- Proposition 7.1 and Lemmas 7.2–7.3. -/
theorem upper_and_localization : ∃ c : Cells, c.Lines ∧ c.AmplitudeBound ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧ g.Localization c A := by sorry
/-- (8.1), (9.3) and the coefficient from (2.6). -/
theorem initial_frequency : ∃ (c : Cells) (Z₀ Z₄ : Line), c.CellTheory ∧ c.ZEquation 0 Z₀ ∧ c.ZEquation 4 Z₄ ∧ let d := c.cubic Z₀ Z₄
    0 < d ∧ HasDerivAt c.k (-d/c.a) 0 ∧ ∀ g : Geometry, g.Admissible → (∀ y, HasDerivAt (g.K₀ c y) (-d/(g.κ y*c.a)) 0) ∧
      HasDerivAt (g.D₀ c) ((-d/c.a) * ∫ y in (0 : ℝ)..g.ell, (g.κ y)⁻¹) 0 ∧ deriv (g.D₀ c) 0 < 0 ∧
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y, ∀ I ∈ Ico 0 (g.Imax c), let F := fun x : Pt => g.Wpath c ρ y x.1 x.2 I
        g.Kpath c (ρ,y,I) * sqMass (slab tau) (dy F) / tau = I := by sorry
/-- Proposition 8.1 and the section identity (8.13). -/
theorem phase_realization : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ p : Approximation, p.Realization g c A I₀ ∧ p.SectionIdentity g I₀ := by sorry
/-- Lemma 8.2 including zero action along the entire slope path. -/
theorem frozen_kernel : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → g.FrozenKernel c := by sorry
/-- (9.5)–(9.6) and Proposition 9.1. -/
theorem phase_integral : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → g.Endpoint c ∧
      ∃ A : ℝ → Field, g.Upper c A ∧ ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ p : Approximation, p.Realization g c A I₀ ∧ g.FirstShift c p := by sorry
/-- Proposition 9.2, Lemma 9.3 and the complementary equation (9.19). -/
theorem separated_levels : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ b : Waves, b.p.Realization g c A I₀ ∧
        ∀ P : ℝ, 0 < P → b.Quantization g I₀ P ∧ b.p.CylinderGap g c A I₀ P ∧ b.TransferGap g A I₀ P ∧ b.Complement g A I₀ P := by sorry
/-- Proposition 10.1 with the tube and the reference alternatives. -/
theorem capture : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ p : Approximation, p.Realization g c A I₀ ∧ p.SectionIdentity g I₀ ∧ p.Capture g A I₀ := by sorry
/-- Lemma 12.1. -/
theorem frozen_deformation : ∃ c : Cells, c.CellTheory ∧ Deformation.SpectralDeformation c := by sorry
/-- Lemma 12.2. -/
theorem growing_fields : ∃ c : Cells, c.CellTheory ∧ Deformation.SpectralDeformation c ∧ Deformation.Growing c := by sorry
/-- Lemma 12.3 and the marked-section assertions (12.7), (12.9). -/
theorem physical_levels : ∃ c : Cells, c.CellTheory ∧ ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧ g.SameLevel c A := by sorry
end Tangential.Support
end
