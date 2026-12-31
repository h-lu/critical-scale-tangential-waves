module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part169 : Box.check 14 2 ⟨2123366400,2477260800,5898240000,6094848000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part170 : Box.check 14 2 ⟨2123366400,2477260800,6094848000,6291456000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part171 : Box.check 15 1 ⟨2477260800,2831155200,5898240000,6291456000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part172 : Box.check 12 1 ⟨1415577600,1592524800,5505024000,5701632000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part173 : Box.check 12 1 ⟨1592524800,1769472000,5505024000,5701632000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part174 : Box.check 11 2 ⟨1415577600,1592524800,5505024000,5603328000,10734796800,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
