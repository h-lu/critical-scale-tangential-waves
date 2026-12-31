module
public import Proofs.Expansion.Smooth

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {δ T : ℝ} {F : Data}

def first (F : Data) : Field := fun p => limUnder (𝓝[>] (0:ℝ)) (fun t => F t p)
def rest (F : Data) : ℕ → Data
  | 0 => F
  | n+1 => rem (rest F n) (first (rest F n))
def term (F : Data) (n : ℕ) : Field := first (rest F n)

def Repeat (T : ℝ) (F : Data) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y s, F t (y+T,s) = F t (y,s)

lemma All.first (h : All δ F) (hd : 0 < δ) : First F (first F) := by
  obtain ⟨f,hf,_⟩ := h.series.extract hd
  intro p
  rw [Expansion.first,(hf p).limUnder_eq]
  exact hf p

lemma All.rest (h : All δ F) (hd : 0 < δ) (n : ℕ) : All δ (Expansion.rest F n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail hd (ih.first hd)

lemma first_repeat (h : All δ F) (hd : 0 < δ) (hp : Repeat T F) (y s : ℝ) :
    first F (y+T,s) = first F (y,s) :=
  tendsto_nhds_unique ((h.first hd (y+T,s)).congr' (hp.mono fun _ ht => ht y s)) (h.first hd (y,s))

lemma rest_repeat (h : All δ F) (hd : 0 < δ) (hp : Repeat T F) (n : ℕ) :
    Repeat T (rest F n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have he := first_repeat (h.rest hd n) hd ih
    filter_upwards [ih] with t ht y s
    rw [rest,rem_value,ht,he,rem_value]

lemma term_smooth (h : All δ F) (hd : 0 < δ) (hp : Repeat T F) (n : ℕ) :
    ContDiff ℝ ∞ (term F n) ∧ ∀ y s, term F n (y+T,s) = term F n (y,s) := by
  have hk := h.rest hd n
  exact ⟨hk.smooth hd (hk.first hd),first_repeat hk hd (rest_repeat h hd hp n)⟩

lemma term_growth (h : All δ F) (hd : 0 < δ) (n i j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ y s : ℝ, |mixed (term F n) i j (y,s)| ≤ C * (1+|s|)^N := by
  have hk := h.rest hd n
  obtain ⟨C,hC,N,hB⟩ := hk.growth hd (hk.first hd) i j
  exact ⟨C,hC,N,fun y s => hB (y,s)⟩

lemma remainder_identity {h : ℝ} (hh : 0 < h) (F : Data) (n : ℕ) :
    (fun z => F h z - ∑ m ∈ Finset.range n, h^m * term F m z) = h^n • rest F n h := by
  funext z
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,rest,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,rem_value,term,pow_succ,mul_assoc,mul_div_cancel₀ _ hh.ne',mul_sub]

end Tangential.Wall.Expansion
