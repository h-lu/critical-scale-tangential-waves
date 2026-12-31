module
public import Proofs.GrowingAxis.Level
public import Proofs.Stress.Sign
public import Proofs.Mixture.Eigenvalue

/-! Selection of endpoint growth rates on the stress interval, allowing smaller bounds away from zero. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation LineForm
open scoped RealInnerProductSpace

variable {c : Cells} {ν d b : ℝ}

def first (c : Cells) := c.μ / √c.v₀
def second (c : Cells) := √(level (LineDomain univ) (lineMass univ) (lineQ univ c.V) 2)

lemma first_pos (hc : c.Lines) : 0 < first c :=
  div_pos hc.mu_pos (Real.sqrt_pos.mpr hc.v₀_pos)

lemma first_sq (hc : c.Lines) : (first c)^2 = c.μ^2/c.v₀ := by
  rw [first,div_pow,Real.sq_sqrt hc.v₀_pos.le]

lemma admissible (hc : c.Lines) : first c < 3/2 := by
  have hh : (first c)^2 ≤ 3/2 := by
    rw [first_sq hc,div_le_iff₀ hc.v₀_pos]
    linarith only [hc.eigenvalue_le]
  nlinarith only [hh]

def UpperRate (c : Cells) (ν : ℝ) :=
  first c < ν ∧ ν < min (3/2) (second c) ∧
  ∃ b, Separated c c.upper c.φplus (c.μ^2) b ∧ ν^2 < b

def LowerRate (c : Cells) (d : ℝ) :=
  0 < d ∧ ∃ b, Separated c c.lower c.φ (-c.a) b ∧ d^2 < b

theorem upper_rate (hc : c.Lines) (hb : first c < b) : ∃ ν, UpperRate c ν ∧ ν < b := by
  obtain ⟨a,ha⟩ := separate hc hc.upper_spectrum
  have hi : first c < √a := by
    rw [Real.lt_sqrt (first_pos hc).le,first_sq hc]
    exact ha.2.1
  obtain ⟨ν,hν,h⟩ := exists_between (lt_min (lt_min (admissible hc) hi) hb)
  obtain ⟨⟨h0,h1⟩,h2⟩ := (lt_min_iff.mp h).imp_left lt_min_iff.mp
  have hv := (first_pos hc).trans hν
  exact ⟨ν,⟨hν,lt_min h0 (h1.trans_le (Real.sqrt_le_sqrt (level_lower hc ha))),
    a,ha,(Real.lt_sqrt hv.le).mp h1⟩,h2⟩

theorem lower_rate (hc : c.Lines) (hb : 0 < b) : ∃ d, LowerRate c d ∧ d < b := by
  obtain ⟨a,ha⟩ := separate hc hc.lower_spectrum
  obtain ⟨d,hd,h⟩ := exists_between (lt_min (Real.sqrt_pos.mpr ha.1) hb)
  have h0 := lt_min_iff.mp h
  exact ⟨d,⟨hd,a,ha,(Real.lt_sqrt hd.le).mp h0.1⟩,h0.2⟩

lemma interpolate (hb : 0 < b) (hν : d ≤ ν) :
    ∃ σ : Line, Continuous σ ∧ σ 0 = ν ∧ (∀ t, σ t ∈ Icc d ν) ∧ ∀ t, b ≤ t → σ t = d := by
  let χ : Line := fun t => max 0 (min 1 (1-t/b))
  refine ⟨fun t => d+(ν-d)*χ t,by unfold χ; fun_prop,?_,fun t => ?_,fun t ht => ?_⟩
  · simp [χ]
  · have hl : 0 ≤ χ t := le_max_left _ _
    have hu : χ t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hn := sub_nonneg.mpr hν
    exact ⟨le_add_of_nonneg_right (mul_nonneg hn hl),by
      linarith only [mul_le_mul_of_nonneg_left hu hn]⟩
  · have hx : 1-t/b ≤ 0 := sub_nonpos.mpr ((one_le_div hb).mpr ht)
    simp [χ,max_eq_left ((min_le_right _ _).trans hx)]

theorem line_rates {b : ℝ} (hb : 0 < b) (hB : b ≤ c.HStar)
    (hu : UpperRate c ν) (hl : LowerRate c d) (hle : d ≤ ν) :
    ∃ σ : Line, ContinuousOn σ (Icc 0 c.HStar) ∧ (∀ H ∈ Icc 0 c.HStar, 0 < σ H) ∧
      first c < σ 0 ∧ σ 0 < min (3/2) (second c) ∧
      σ 0 = ν ∧ σ c.HStar = d ∧ (∀ H, σ H ≤ ν) ∧ ∀ H, b ≤ H → σ H = d := by
  obtain ⟨σ,h,he,hr,hs⟩ := interpolate hb hle
  exact ⟨σ,h.continuousOn,fun H _ => hl.1.trans_le (hr H).1,
    hu.1.trans_eq he.symm,he.trans_lt hu.2.1,he,hs _ hB,fun H => (hr H).2,hs⟩

end Tangential.GrowingAxis

