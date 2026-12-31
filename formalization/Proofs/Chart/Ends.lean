module
public import Proofs.Chart.Tests
public import Proofs.Chart.Data

/-! Endpoint checks on the specified integer data. -/
public section
namespace Tangential.Certificate.Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option Elab.async false

theorem atLeft : firstEnds chart = true := by decide +kernel
theorem positive : D < yAt chart := by decide +kernel
theorem joined : connection chart = true := by decide +kernel

end Tangential.Certificate.Chart
