module
public import Proofs.Chart.Legal
public import Proofs.Chart.Ends
public import Proofs.Chart.XBounds
public import Proofs.Chart.XFirst
public import Proofs.Chart.XLast
public import Proofs.Chart.YBounds
public import Proofs.Chart.YFirst
public import Proofs.Chart.YLast

/-! The full integer certificate for both chart equations. -/
public section
namespace Tangential.Certificate.Chart

theorem verifiedX : chart.Checked false := by
  refine ⟨Xshape,Xsize,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact Xk0
    · exact Xk1
    · exact Xk2
    · exact Xk3
    · exact Xk4
    · exact Xk5
    · exact Xk6
  intro i hi
  interval_cases i
  · exact XR0
  · exact XR1
  · exact XR2
  · exact XR3
  · exact XR4
  · exact XR5
  · exact XR6
  · exact XR7
  · exact XR8
  · exact XR9
  · exact XR10
  · exact XR11
  · exact XR12
  · exact XR13

theorem verifiedY : chart.Checked true := by
  refine ⟨Yshape,Ysize,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact Yk0
    · exact Yk1
    · exact Yk2
    · exact Yk3
    · exact Yk4
    · exact Yk5
    · exact Yk6
  intro i hi
  interval_cases i
  · exact YR0
  · exact YR1
  · exact YR2
  · exact YR3
  · exact YR4
  · exact YR5
  · exact YR6
  · exact YR7
  · exact YR8
  · exact YR9
  · exact YR10
  · exact YR11
  · exact YR12
  · exact YR13

theorem verified (s : Bool) : chart.Checked s := by
  cases s
  · exact verifiedX
  exact verifiedY

end Tangential.Certificate.Chart
