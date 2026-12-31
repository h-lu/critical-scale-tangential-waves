module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part083 : Box.check 10 0 ⟨1238630400,1415577600,5799936000,5898240000,11501568000,11757158400⟩ = true :=
  by decide +kernel

theorem part084 : Box.check 10 0 ⟨1061683200,1238630400,5701632000,5799936000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part085 : Box.check 10 0 ⟨1061683200,1238630400,5701632000,5799936000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part086 : Box.check 9 1 ⟨1061683200,1150156800,5799936000,5898240000,11757158400,12012748800⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
