module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part050 : Box.check 15 1 ⟨707788800,1061683200,5111808000,5505024000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part051 : Box.check 14 2 ⟨1061683200,1415577600,5111808000,5308416000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part052 : Box.check 12 1 ⟨1061683200,1238630400,5308416000,5505024000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part053 : Box.check 12 1 ⟨1238630400,1415577600,5308416000,5505024000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part054 : Box.check 13 0 ⟨1061683200,1415577600,5308416000,5505024000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part055 : Box.check 19 0 ⟨0,1415577600,5505024000,6291456000,8178892800,10223616000⟩ = true :=
  by decide +kernel

theorem part056 : Box.check 18 1 ⟨0,707788800,5505024000,6291456000,10223616000,12268339200⟩ = true :=
  by decide +kernel

theorem part057 : Box.check 15 1 ⟨707788800,1061683200,5505024000,5898240000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part058 : Box.check 13 0 ⟨1061683200,1415577600,5505024000,5701632000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part059 : Box.check 12 1 ⟨1061683200,1238630400,5505024000,5701632000,10734796800,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
