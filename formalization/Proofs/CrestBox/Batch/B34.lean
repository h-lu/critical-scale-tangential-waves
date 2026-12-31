module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part195 : Box.check 13 0 ⟨1769472000,2123366400,5898240000,6094848000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part196 : Box.check 13 0 ⟨1769472000,2123366400,5898240000,6094848000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part197 : Box.check 12 1 ⟨1769472000,1946419200,6094848000,6291456000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part198 : Box.check 12 1 ⟨1946419200,2123366400,6094848000,6291456000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part199 : Box.check 13 0 ⟨1769472000,2123366400,6094848000,6291456000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part200 : Box.check 11 2 ⟨1415577600,1592524800,5898240000,5996544000,11245977600,11757158400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
