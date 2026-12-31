module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part175 : Box.check 11 2 ⟨1415577600,1592524800,5603328000,5701632000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part176 : Box.check 12 1 ⟨1592524800,1769472000,5505024000,5701632000,10734796800,11245977600⟩ = true :=
  by decide +kernel

theorem part177 : Box.check 12 1 ⟨1415577600,1592524800,5701632000,5898240000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part178 : Box.check 12 1 ⟨1592524800,1769472000,5701632000,5898240000,10223616000,10734796800⟩ = true :=
  by decide +kernel

theorem part179 : Box.check 11 2 ⟨1415577600,1592524800,5701632000,5799936000,10734796800,11245977600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
