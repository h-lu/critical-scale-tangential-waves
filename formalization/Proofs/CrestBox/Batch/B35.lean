module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part201 : Box.check 11 2 ⟨1415577600,1592524800,5996544000,6094848000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part202 : Box.check 12 1 ⟨1592524800,1769472000,5898240000,6094848000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part203 : Box.check 13 0 ⟨1415577600,1769472000,5898240000,6094848000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part204 : Box.check 10 0 ⟨1415577600,1592524800,6094848000,6193152000,11245977600,11501568000⟩ = true :=
  by decide +kernel

theorem part205 : Box.check 10 0 ⟨1415577600,1592524800,6094848000,6193152000,11501568000,11757158400⟩ = true :=
  by decide +kernel

theorem part206 : Box.check 10 0 ⟨1415577600,1592524800,6193152000,6291456000,11245977600,11501568000⟩ = true :=
  by decide +kernel

theorem part207 : Box.check 10 0 ⟨1415577600,1592524800,6193152000,6291456000,11501568000,11757158400⟩ = true :=
  by decide +kernel

theorem part208 : Box.check 12 1 ⟨1592524800,1769472000,6094848000,6291456000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part209 : Box.check 13 0 ⟨1415577600,1769472000,6094848000,6291456000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part210 : Box.check 15 1 ⟨1769472000,2123366400,5898240000,6291456000,11245977600,12268339200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
