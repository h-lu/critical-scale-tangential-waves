module
public import Proofs.TrialBound.Finish

/-! Lemma 6.2 with the closed intervals and the original graph-jet witnesses. -/
public noncomputable section
namespace Tangential

theorem Support.trial_inequalities : ∃ c : Cells, c.Lines ∧ Trials.Bounds c.upper := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,Certificate.TrialBound.bounds hl.isUpper⟩

end Tangential
