module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part134 : Box.check 15 1 ⟨1769472000,2123366400,4718592000,5111808000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part135 : Box.check 16 0 ⟨1415577600,2123366400,5111808000,5505024000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part136 : Box.check 14 2 ⟨1415577600,1769472000,5111808000,5308416000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part137 : Box.check 14 2 ⟨1415577600,1769472000,5308416000,5505024000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part138 : Box.check 14 2 ⟨1769472000,2123366400,5111808000,5308416000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part139 : Box.check 14 2 ⟨1769472000,2123366400,5308416000,5505024000,9201254400,10223616000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
