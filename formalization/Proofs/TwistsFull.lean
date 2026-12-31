module
public import Proofs.Band.Uniform

/-! One choice of the line, pulse, cylinders, period and frequency
satisfies all five components of the second principal statement. -/
public noncomputable section
namespace Tangential
variable {c : Cells} {F : ℝ → Field} {P : Line}

theorem ActionData.long_period (h : ActionData c F P) : c.LongPeriod :=
  h.long_period_of_band (Band.uniform h.toPeriodData)

theorem ActionData.theory (h : ActionData c F P) : c.CellTheory :=
  ⟨h.planar,h.stress,h.frequency,h.twists,h.long_period⟩

theorem Support.all_twists_and_tail : ∃ c : Cells, c.Lines ∧ c.StressFamily ∧
    c.FrequencyLaw ∧ c.AllTwists ∧ c.LongPeriod := by
  obtain ⟨c,F,P,h⟩ := action_data
  exact ⟨c,h.lines,h.stress,h.frequency,h.twists,h.long_period⟩

/-- Theorems 4.3 and 6.1 and Propositions 6.3–6.4 for the very same family. -/
theorem stress_period_and_twists : ∃ c : Cells, c.CellTheory := by
  obtain ⟨c,F,P,h⟩ := action_data
  exact ⟨c,h.theory⟩

end Tangential
