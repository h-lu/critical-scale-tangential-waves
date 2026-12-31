module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part079 : Box.check 11 2 ⟨1061683200,1238630400,5799936000,5898240000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part080 : Box.check 10 0 ⟨1238630400,1415577600,5701632000,5799936000,11245977600,11501568000⟩ = true :=
  by decide +kernel

theorem part081 : Box.check 10 0 ⟨1238630400,1415577600,5701632000,5799936000,11501568000,11757158400⟩ = true :=
  by decide +kernel

theorem part082 : Box.check 10 0 ⟨1238630400,1415577600,5799936000,5898240000,11245977600,11501568000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
