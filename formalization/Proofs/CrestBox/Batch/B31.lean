module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part183 : Box.check 16 0 ⟨1415577600,2123366400,5505024000,5898240000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part184 : Box.check 12 1 ⟨1415577600,1592524800,5898240000,6094848000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part185 : Box.check 12 1 ⟨1592524800,1769472000,5898240000,6094848000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part186 : Box.check 11 2 ⟨1415577600,1592524800,5898240000,5996544000,10734796800,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
