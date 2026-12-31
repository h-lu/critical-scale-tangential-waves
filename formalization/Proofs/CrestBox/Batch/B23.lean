module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part140 : Box.check 17 2 ⟨2123366400,2831155200,4718592000,5111808000,8178892800,10223616000⟩ = true :=
  by decide +kernel

theorem part141 : Box.check 15 1 ⟨2123366400,2477260800,5111808000,5505024000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part142 : Box.check 15 1 ⟨2477260800,2831155200,5111808000,5505024000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part143 : Box.check 16 0 ⟨2123366400,2831155200,5111808000,5505024000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part144 : Box.check 17 2 ⟨1415577600,2123366400,4718592000,5111808000,10223616000,12268339200⟩ = true :=
  by decide +kernel

theorem part145 : Box.check 14 2 ⟨1415577600,1769472000,5111808000,5308416000,10223616000,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
