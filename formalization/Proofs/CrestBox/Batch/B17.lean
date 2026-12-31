module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part110 : Box.check 10 0 ⟨1061683200,1238630400,5996544000,6094848000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part111 : Box.check 9 1 ⟨1061683200,1150156800,5996544000,6094848000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part112 : Box.check 8 2 ⟨1150156800,1238630400,5996544000,6045696000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part113 : Box.check 8 2 ⟨1150156800,1238630400,6045696000,6094848000,12012748800,12268339200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
