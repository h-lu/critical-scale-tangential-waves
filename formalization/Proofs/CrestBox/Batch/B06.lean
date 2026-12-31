module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part042 : Box.check 16 0 ⟨707788800,1415577600,4718592000,5111808000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part043 : Box.check 16 0 ⟨707788800,1415577600,4718592000,5111808000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part044 : Box.check 15 1 ⟨707788800,1061683200,5111808000,5505024000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part045 : Box.check 14 2 ⟨1061683200,1415577600,5111808000,5308416000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part046 : Box.check 13 0 ⟨1061683200,1415577600,5308416000,5505024000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part047 : Box.check 12 1 ⟨1061683200,1238630400,5308416000,5505024000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part048 : Box.check 11 2 ⟨1238630400,1415577600,5308416000,5406720000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part049 : Box.check 11 2 ⟨1238630400,1415577600,5406720000,5505024000,10734796800,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
