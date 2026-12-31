module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part114 : Box.check 10 0 ⟨1238630400,1415577600,5898240000,5996544000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part115 : Box.check 10 0 ⟨1238630400,1415577600,5898240000,5996544000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part116 : Box.check 10 0 ⟨1238630400,1415577600,5996544000,6094848000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part117 : Box.check 10 0 ⟨1238630400,1415577600,5996544000,6094848000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part118 : Box.check 12 1 ⟨1061683200,1238630400,6094848000,6291456000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part119 : Box.check 10 0 ⟨1238630400,1415577600,6094848000,6193152000,11245977600,11501568000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
