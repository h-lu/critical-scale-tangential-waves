module
public import Proofs.Ends.Green

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

theorem Support.end_constraints : ∃ c : Cells, c.Lines ∧ c.TraceConstraints := by
  obtain ⟨c,h⟩ := stress_period_and_twists
  exact ⟨c,h.1.1,Ends.trace_constraints h.1⟩

end Tangential
