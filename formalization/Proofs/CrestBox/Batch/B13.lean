module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part087 : Box.check 9 1 ⟨1150156800,1238630400,5799936000,5898240000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part088 : Box.check 9 1 ⟨1061683200,1150156800,5799936000,5898240000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part089 : Box.check 9 1 ⟨1150156800,1238630400,5799936000,5898240000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part090 : Box.check 12 1 ⟨1238630400,1415577600,5701632000,5898240000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part091 : Box.check 15 1 ⟨707788800,1061683200,5898240000,6291456000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part092 : Box.check 14 2 ⟨1061683200,1415577600,5898240000,6094848000,10223616000,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
