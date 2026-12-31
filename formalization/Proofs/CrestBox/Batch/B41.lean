module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part243 : Box.check 10 0 ⟨884736000,1061683200,6094848000,6193152000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part244 : Box.check 10 0 ⟨884736000,1061683200,6094848000,6193152000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part245 : Box.check 11 2 ⟨884736000,1061683200,6193152000,6291456000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part246 : Box.check 13 0 ⟨707788800,1061683200,6094848000,6291456000,12779520000,13290700800⟩ = true :=
  by decide +kernel

theorem part247 : Box.check 8 2 ⟨1061683200,1150156800,5898240000,5947392000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part248 : Box.check 8 2 ⟨1061683200,1150156800,5947392000,5996544000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part249 : Box.check 9 1 ⟨1150156800,1238630400,5898240000,5996544000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part250 : Box.check 10 0 ⟨1061683200,1238630400,5898240000,5996544000,12523929600,12779520000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
