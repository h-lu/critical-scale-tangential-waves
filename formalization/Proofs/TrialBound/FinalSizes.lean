module
public import Proofs.TrialBound.Sup

/-! Strict scalar comparisons for the saved panel coefficients. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

lemma p23_large : Large p23 := by unfold Large; decide +kernel
lemma p23_small : Small p23 := by unfold Small; decide +kernel
lemma p22_near : Near p22 p23 := by unfold Near; decide +kernel

end Tangential.Certificate.TrialBound
