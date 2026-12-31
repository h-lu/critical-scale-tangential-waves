module
public import Proofs.IndexLimit.Ends

/-! Additive bounds on an arclength interval and conversion from the limiting cell to the actual fast coordinates. -/
@[expose] public noncomputable section
namespace Tangential.IndexSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {p : Data} {F : ℕ → Data} {φ ψ : ℕ → ℕ} {X L : Steps} {K : Line}

def Bracket (p : Data) (a b v e : ℝ) :=
  ∃ i j : ℕ, v-e ≤ (i:ℝ) ∧ (j:ℝ) ≤ v+e ∧ p.Lower a b i ∧ p.Upper a b j

lemma Bracket.add (h₁ : Bracket p a b v e) (h₂ : Bracket p b z w ε)
    (hab : a ≤ b) (hbz : b ≤ z) : Bracket p a z (v+w) (e+ε) := by
  obtain ⟨i,j,hi,hj,hl,hu⟩ := h₁
  obtain ⟨m,n,hm,hn,hl',hu'⟩ := h₂
  exact ⟨i+m,j+n,by push_cast; linarith,by push_cast; linarith,hl.add hl' hab hbz,hu.add hu' hab hbz⟩

lemma Bracket.enlarge (h : Bracket p a b v e) (h₁ : w-ε ≤ v-e) (h₂ : v+e ≤ w+ε) :
    Bracket p a b w ε := by
  obtain ⟨i,j,hi,hj,hl,hu⟩ := h
  exact ⟨i,j,h₁.trans hi,hj.trans h₂,hl,hu⟩

def Fits (F : ℕ → Data) (X : Steps) (k ε : ℝ) :=
  ∃ T ≥ 1, ∀ᶠ s in atTop, Bracket (F s) (X s) (X s+T) (k*T) (ε*T)

def Covers (F : ℕ → Data) (L : Steps) (l : ℝ) (K : Line) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ X : Steps, ∀ y ∈ Icc 0 l,
    Tendsto (fun n => L (φ n)*X n) atTop (𝓝 y) →
    ∀ ε > 0, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Fits (F ∘ φ ∘ ψ) (X ∘ ψ) (K y) ε

lemma fits (hr : 0 < r)
    (hh : Attains (fun s => (F s).zoom r (X s)) (1/r) k (ε*r)) :
    Fits F X (k/r) ε := by
  obtain ⟨T,hT,i,j,hi,hj,h⟩ := hh
  refine ⟨r*T,(div_le_iff₀' hr).mp hT,?_⟩
  filter_upwards [h] with s hs
  refine ⟨i,j,?_,?_,Data.lower_at hr hs.1,Data.upper_at hr hs.2⟩
  · rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
    linarith only [hi]
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
  linarith only [hj]

def expected (K : Line) (h a b : ℝ) := (∫ y in h*a..h*b, K y) / h

lemma expected_add (hK : Continuous K) (h a b z : ℝ) :
    expected K h a b + expected K h b z = expected K h a z := by
  rw [expected,expected,expected,← add_div,intervalIntegral.integral_add_adjacent_intervals
    (hK.intervalIntegrable _ _) (hK.intervalIntegrable _ _)]

lemma expected_bounds (hK : Continuous K) (hh : 0 < h) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc (h*a) (h*b), K t ∈ Icc α β) :
    α*(b-a) ≤ expected K h a b ∧ expected K h a b ≤ β*(b-a) := by
  have ht := mul_le_mul_of_nonneg_left hab hh.le
  have hi := hK.intervalIntegrable (μ:=volume) (h*a) (h*b)
  have h₁ := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c:=α)) hi
    (fun t h => (hg t h).1)
  have h₂ := intervalIntegral.integral_mono_on ht hi (intervalIntegrable_const (c:=β))
    (fun t h => (hg t h).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  unfold expected
  rw [le_div_iff₀ hh,div_le_iff₀ hh]
  constructor <;> linarith only [h₁,h₂]

end Tangential.IndexSum
