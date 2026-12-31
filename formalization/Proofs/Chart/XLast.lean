module
public import Proofs.Chart.Data
public import Proofs.Chart.Dyadic

@[expose] public section
namespace Tangential.Certificate.Chart
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem XR7 : chart.error false 7 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR8 : chart.error false 8 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR9 : chart.error false 9 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR10 : chart.error false 10 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR11 : chart.error false 11 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR12 : chart.error false 12 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem XR13 : chart.error false 13 = true := by
  rw [← Data.error_eq]
  decide +kernel

end Tangential.Certificate.Chart
