module
public import Proofs.Chart.Data
public import Proofs.Chart.Dyadic

@[expose] public section
namespace Tangential.Certificate.Chart
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem YR0 : chart.error true 0 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR1 : chart.error true 1 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR2 : chart.error true 2 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR3 : chart.error true 3 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR4 : chart.error true 4 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR5 : chart.error true 5 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR6 : chart.error true 6 = true := by
  rw [← Data.error_eq]
  decide +kernel

end Tangential.Certificate.Chart
