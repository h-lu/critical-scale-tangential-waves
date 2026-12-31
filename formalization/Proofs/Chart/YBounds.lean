module
public import Proofs.Chart.Data
public import Proofs.Chart.Dyadic

@[expose] public section
namespace Tangential.Certificate.Chart
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem Yshape : chart.structureTest true = true := by decide +kernel
theorem Ysize : chart.sizes true = true := by decide +kernel
theorem Yfloor : chart.kfloor = true := by
  rw [← Data.kfloor_eq]
  decide +kernel
theorem Yk0 : chart.kcheck true 0 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Yk1 : chart.kcheck true 1 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Yk2 : chart.kcheck true 2 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Yk3 : chart.kcheck true 3 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Yk4 : chart.kcheck true 4 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Yk5 : chart.kcheck true 5 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel
theorem Yk6 : chart.kcheck true 6 = true := by
  rw [← Data.kcheck_eq]
  decide +kernel

end Tangential.Certificate.Chart
