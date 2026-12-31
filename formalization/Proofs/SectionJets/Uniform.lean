module
public import Proofs.SectionJets.Subsequence

/-! One family of exponential derivative bounds for every matched unit direction. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open SmoothLimit
variable {c : Cells}

lemma uniform_varying (hc : c.Planar) (i j : ℕ) :
    ∃ C > 0, ∀ W R, PositiveCell c.upper W → UnitFrame W R → ∀ s,
      |mixed R i j (s,0)| ≤ C * exp (-1*|s|) := by
  by_contra! hn
  choose W R hw hr s hb using fun n : ℕ => hn (n+1 : ℝ) (by positivity)
  obtain ⟨σ,f,hσ,hf,hl⟩ := hc.1.isUpper.extract hw
  have hu : Matched (c.U f) := by
    rw [hc.1.matched_iff]
    by_cases he : f = 0
    · exact Or.inl he
    exact Or.inr (hc.1.isUpper.limit (F:=W ∘ σ) (fun n => hw _) hf hl he)
  obtain ⟨r,hp⟩ := pick hc hu
  obtain ⟨a,ha,hj,_⟩ := variable_limit (W:=W ∘ σ) (R:=R ∘ σ)
    hc (fun n => hw _) (fun n => hr _) hp hl
  obtain ⟨C,_,hC⟩ := hj i j
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (hσ.comp ha).tendsto_atTop
  obtain ⟨n,hn,hl'⟩ := (hC.and (ht.eventually (eventually_ge_atTop C))).exists
  apply (hb (σ (a n))).not_ge
  exact (hn _).trans (mul_le_mul_of_nonneg_right
    (hl'.trans (le_add_of_nonneg_right one_pos.le)) (exp_pos _).le)

theorem uniform (hc : c.Planar) (i j : ℕ) :
    ∃ C > 0, ∀ W R, Pick c W R → ∀ p, |mixed R i j p| ≤ C * exp (-1*|p.1|) := by
  obtain ⟨C,hC,hc'⟩ := uniform_varying hc i j
  obtain ⟨A,hA,ha⟩ := ((lines_decay hc.1).1.scaled univ) i j
  obtain ⟨B,hB,hb⟩ := ((lines_decay hc.1).2.scaled univ) i j
  refine ⟨A+B+C,by positivity,fun W R h p => ?_⟩
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨hw,hr⟩
  · have ht := ha p.1 p.2 (mem_univ _)
    simp only [one_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  · have ht := hb p.1 p.2 (mem_univ _)
    simp only [one_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  have hu := hr.shift (hw.smooth hc.1.isUpper) p.2
  have ht := hc' _ _ (hw.shift p.2) hu p.1
  rw [mixed_shift hr.smooth,shift,zero_add] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

end Tangential.SectionJets
