module
public import Proofs.Chart.Data
public import Proofs.Chart.Dyadic

@[expose] public section
namespace Tangential.Certificate.Chart
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem YR7 : chart.error true 7 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR8 : chart.error true 8 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR9 : chart.error true 9 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR10 : chart.error true 10 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR11 : chart.error true 11 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR12 : chart.error true 12 = true := by
  rw [← Data.error_eq]
  decide +kernel
theorem YR13 : chart.error true 13 = true := by
  rw [← Data.error_eq]
  decide +kernel

end Tangential.Certificate.Chart
