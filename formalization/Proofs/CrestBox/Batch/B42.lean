module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part251 : Box.check 8 2 ⟨1061683200,1150156800,5996544000,6045696000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part252 : Box.check 8 2 ⟨1061683200,1150156800,6045696000,6094848000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part253 : Box.check 9 1 ⟨1150156800,1238630400,5996544000,6094848000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part254 : Box.check 10 0 ⟨1061683200,1238630400,5996544000,6094848000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part255 : Box.check 12 1 ⟨1238630400,1415577600,5898240000,6094848000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part256 : Box.check 13 0 ⟨1061683200,1415577600,5898240000,6094848000,12779520000,13290700800⟩ = true :=
  by decide +kernel

theorem part257 : Box.check 9 1 ⟨1061683200,1150156800,6094848000,6193152000,12268339200,12523929600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
