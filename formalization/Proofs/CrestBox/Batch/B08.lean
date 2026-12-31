module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part060 : Box.check 11 2 ⟨1238630400,1415577600,5505024000,5603328000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part061 : Box.check 11 2 ⟨1238630400,1415577600,5603328000,5701632000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part062 : Box.check 13 0 ⟨1061683200,1415577600,5701632000,5898240000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part063 : Box.check 12 1 ⟨1061683200,1238630400,5701632000,5898240000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part064 : Box.check 11 2 ⟨1238630400,1415577600,5701632000,5799936000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part065 : Box.check 11 2 ⟨1238630400,1415577600,5799936000,5898240000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part066 : Box.check 14 2 ⟨707788800,1061683200,5505024000,5701632000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part067 : Box.check 13 0 ⟨707788800,1061683200,5701632000,5898240000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part068 : Box.check 12 1 ⟨707788800,884736000,5701632000,5898240000,11757158400,12268339200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
