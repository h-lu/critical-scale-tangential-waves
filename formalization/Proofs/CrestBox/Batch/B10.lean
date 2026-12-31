module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part073 : Box.check 10 0 ⟨1238630400,1415577600,5603328000,5701632000,11245977600,11501568000⟩ = true :=
  by decide +kernel

theorem part074 : Box.check 10 0 ⟨1238630400,1415577600,5603328000,5701632000,11501568000,11757158400⟩ = true :=
  by decide +kernel

theorem part075 : Box.check 11 2 ⟨1061683200,1238630400,5505024000,5603328000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part076 : Box.check 11 2 ⟨1061683200,1238630400,5603328000,5701632000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part077 : Box.check 12 1 ⟨1238630400,1415577600,5505024000,5701632000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part078 : Box.check 11 2 ⟨1061683200,1238630400,5701632000,5799936000,11245977600,11757158400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
