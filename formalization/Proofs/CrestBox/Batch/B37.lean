module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part217 : Box.check 14 2 ⟨707788800,1061683200,5505024000,5701632000,12268339200,13290700800⟩ = true :=
  by decide +kernel

theorem part218 : Box.check 12 1 ⟨707788800,884736000,5701632000,5898240000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part219 : Box.check 11 2 ⟨884736000,1061683200,5701632000,5799936000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part220 : Box.check 9 1 ⟨884736000,973209600,5799936000,5898240000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part221 : Box.check 8 2 ⟨973209600,1061683200,5799936000,5849088000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part222 : Box.check 8 2 ⟨973209600,1061683200,5849088000,5898240000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part223 : Box.check 10 0 ⟨884736000,1061683200,5799936000,5898240000,12523929600,12779520000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
