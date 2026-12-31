module
public import Proofs.Chart.Data
public import Proofs.Chart.Dyadic

@[expose] public section
namespace Tangential.Certificate.Chart
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem XR0 : chart.error false 0 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR1 : chart.error false 1 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR2 : chart.error false 2 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR3 : chart.error false 3 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR4 : chart.error false 4 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR5 : chart.error false 5 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR6 : chart.error false 6 = true := by
  rw [← Data.error_eq]
  decide +kernel

end Tangential.Certificate.Chart
