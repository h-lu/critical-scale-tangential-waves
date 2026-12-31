module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part146 : Box.check 12 1 ⟨1415577600,1592524800,5308416000,5505024000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part147 : Box.check 12 1 ⟨1592524800,1769472000,5308416000,5505024000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part148 : Box.check 13 0 ⟨1415577600,1769472000,5308416000,5505024000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part149 : Box.check 15 1 ⟨1769472000,2123366400,5111808000,5505024000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part150 : Box.check 16 0 ⟨1415577600,2123366400,5111808000,5505024000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part151 : Box.check 18 1 ⟨2123366400,2831155200,4718592000,5505024000,10223616000,12268339200⟩ = true :=
  by decide +kernel

theorem part152 : Box.check 16 0 ⟨1415577600,2123366400,5505024000,5898240000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part153 : Box.check 15 1 ⟨1415577600,1769472000,5505024000,5898240000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part154 : Box.check 13 0 ⟨1769472000,2123366400,5505024000,5701632000,9201254400,9712435200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
