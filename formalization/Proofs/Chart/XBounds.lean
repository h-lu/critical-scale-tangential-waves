module
public import Proofs.Chart.Data
public import Proofs.Chart.Dyadic

@[expose] public section
namespace Tangential.Certificate.Chart
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem Xshape : chart.structureTest false = true := by decide +kernel
theorem Xsize : chart.sizes false = true := by decide +kernel
theorem Xk0 : chart.kcheck false 0 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Xk1 : chart.kcheck false 1 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Xk2 : chart.kcheck false 2 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Xk3 : chart.kcheck false 3 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Xk4 : chart.kcheck false 4 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Xk5 : chart.kcheck false 5 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Xk6 : chart.kcheck false 6 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel

end Tangential.Certificate.Chart
