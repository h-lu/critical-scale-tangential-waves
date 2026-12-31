module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part231 : Box.check 9 1 ⟨884736000,973209600,5898240000,5996544000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part232 : Box.check 8 2 ⟨973209600,1061683200,5898240000,5947392000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part233 : Box.check 8 2 ⟨973209600,1061683200,5947392000,5996544000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part234 : Box.check 9 1 ⟨884736000,973209600,5996544000,6094848000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part235 : Box.check 8 2 ⟨973209600,1061683200,5996544000,6045696000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part236 : Box.check 8 2 ⟨973209600,1061683200,6045696000,6094848000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part237 : Box.check 9 1 ⟨884736000,973209600,5996544000,6094848000,12523929600,12779520000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
