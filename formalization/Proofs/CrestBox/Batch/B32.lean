module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part187 : Box.check 11 2 ⟨1415577600,1592524800,5996544000,6094848000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part188 : Box.check 11 2 ⟨1592524800,1769472000,5898240000,5996544000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part189 : Box.check 11 2 ⟨1592524800,1769472000,5996544000,6094848000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part190 : Box.check 13 0 ⟨1415577600,1769472000,6094848000,6291456000,10223616000,10734796800⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
