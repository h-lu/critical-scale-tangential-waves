module
public import Waves.Graph

/-!
# Whole-interval trial bounds of Lemma 6.2
Normal integration is ordinary half-line measure and angular integration
uses dα/π on (0,π). Trial functions are even extensions on both axes.
Weak second derivatives allow the zero extension at s=9. No computation
or array of witness values is assumed to establish an estimate.
-/

@[expose] public noncomputable section
namespace Tangential.Trials
open Set MeasureTheory
open scoped ContDiff

def strip : Set Pt := {x | 0 < x.1 ∧ x.2 ∈ Ioo 0 Real.pi}
def N (f : Field) := Real.sqrt (sqMass strip f / Real.pi)
def value (v : GraphJet) := v.1.1
def K (v : GraphJet) : Field := -v.2.2.2
def D (V : Line) (l : ℝ) (v : GraphJet) : Field :=
  fun x => -v.2.1 x + 2*V x.1*value v x + l*K v x
def sup (v : Field) := supAbs univ v

def Trial (v : GraphJet) :=
  GraphDomain v ∧ Continuous (value v) ∧ EvenZ (value v) ∧
    (∀ s z, value v (-s,z) = value v (s,z)) ∧
    ∀ x, 9 ≤ |x.1| → value v x = 0

def PolynomialTrial (n : ℕ) (F : ℝ → GraphJet) :=
  ∃ u : Fin (n+1) → GraphJet, ∀ t : ℝ, F t = ∑ i, (t^i.val) • u i
def ScalarPolynomial (n : ℕ) (f : Line) :=
  ∃ a : Fin (n+1) → ℝ, ∀ t, f t = ∑ i, t^i.val * a i

def trialPrime (F : ℝ → Field) (t : ℝ) : Field := fun x => deriv (fun r => F r x) t
def R₁ (V : Line) (X Y : ℝ → GraphJet) (l : Line) (t : ℝ) : Field :=
  fun x => D V (l t) (X t) x - value (X t) x ^ 2 - t * value (Y t) x ^ 2
def R₂ (V : Line) (X Y : ℝ → GraphJet) (l : Line) (t : ℝ) : Field :=
  fun x => D V (l t) (Y t) x - 2*value (X t) x * value (Y t) x

def normalLevel (V : Line) (X₀ : GraphJet) :=
  level (LineDomain (Ioi 0)) (lineMass (Ioi 0))
    (lineQ (Ioi 0) (fun s => 2*V s - 2*value X₀ (s,0)))

def trialLevel (V : Line) (k : ℝ) (U : GraphJet) :=
  level (StripTest strip) (fun v => sqMass strip v.1)
    (fun v => ∫ x in strip, v.2.1 x ^ 2 + k^2 * v.2.2 x ^ 2 +
      (2*V x.1 - 2*value U x) * v.1 x ^ 2)

def SmallChart (V : Line) (X Y : ℝ → GraphJet) (l : Line) :=
  let X₀ := value (X 0)
  let G := value (Y 0)
  PolynomialTrial 6 X ∧ PolynomialTrial 6 Y ∧ ScalarPolynomial 6 l ∧
  (∀ s α, X₀ (s,α) = X₀ (s,0) ∧ G (s,α) = G (s,0)*Real.cos α) ∧
  2.73 < l 0 ∧ 2.6249 < l 0.193 ∧ l 0.195 < 2.6239 ∧
  2 < N X₀ ∧ 0.99 < N G ∧ N G < 1.01 ∧
  -2.8 < normalLevel V (X 0) 1 ∧ 3.4 < normalLevel V (X 0) 2 ∧
  ∀ t ∈ Icc (0 : ℝ) 0.2,
    Trial (X t) ∧ Trial (Y t) ∧
    Period (value (X t)) Real.pi ∧ shift (value (Y t)) Real.pi = -value (Y t) ∧
    l t ∈ Ioo 2.62 2.75 ∧ |l t-l 0| < 0.13 ∧ deriv l t ∈ Ioo (-1) (-0.5) ∧
    sup (value (X t) - X₀) < 0.13 ∧ sup (value (X t)) < 3.4 ∧
    sup (value (Y t)) < 1.81 ∧ N (K (X t)) < 0.08 ∧ N (K (Y t)-G) < 0.02 ∧
    sup (trialPrime (value ∘ X) t) < 1 ∧ sup (trialPrime (value ∘ Y) t) < 1 ∧
    N (trialPrime (K ∘ X) t) < 1 ∧ N (trialPrime (K ∘ Y) t) < 1 ∧
    (∀ R ∈ ({R₁ V X Y l, R₂ V X Y l} : Set (ℝ → Field)),
      MemLp (R t) 2 (volume.restrict strip) ∧
      MemLp (trialPrime R t) 2 (volume.restrict strip) ∧
      N (R t) < 1/10^6 ∧ N (trialPrime R t) < 1/10^4)

/-- Appendix C.1 lists successive endpoints in units of 10⁻³. -/
def cut (i : Fin 25) : ℝ :=
  (![1620,1613,1605,1595,1580,1560,1535,1500,1455,1400,1340,1260,
     1160,1060,960,860,770,690,620,550,490,435,390,350,320] i : ℝ) / 1000

def margin (i : Fin 24) : ℝ :=
  if i.val < 4 then 0.1 else if i.val < 8 then 0.2 else if i.val < 12 then 0.4 else 0.6

def Middle (V : Line) (X Y : ℝ → GraphJet) (U : Fin 24 → ℝ → GraphJet) :=
  (∀ i : Fin 24, PolynomialTrial 3 (U i) ∧
    ∀ k ∈ Icc (cut i.succ) (cut i.castSucc),
      let v := U i k
      let R := D V (k^2) v - (value v)^2
      Trial v ∧ sup (value v) < 5.5 ∧ 1/2 < N (value v) ∧
      MemLp R 2 (volume.restrict strip) ∧ N R < margin i ^ 2/400 ∧
      margin i < trialLevel V k v 2) ∧
  (∀ i j : Fin 24, i.val+1 = j.val →
    sup (value (U i (cut i.succ)) - value (U j (cut j.castSucc))) < 0.001) ∧
  sup (value (U 0 1.62) - (value (X 0.194) + (0.44 : ℝ) • value (Y 0.194))) < 0.005 ∧
  ∀ s : ℝ, value (U 23 0.32) (s,Real.pi) = 0

def Bounds (V : Line) :=
  ∃ (X Y : ℝ → GraphJet) (l : Line) (U : Fin 24 → ℝ → GraphJet),
    SmallChart V X Y l ∧ Middle V X Y U

end Tangential.Trials
