module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part238 : Box.check 8 2 ⟨973209600,1061683200,5996544000,6045696000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part239 : Box.check 8 2 ⟨973209600,1061683200,6045696000,6094848000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part240 : Box.check 12 1 ⟨707788800,884736000,5898240000,6094848000,12779520000,13290700800⟩ = true :=
  by decide +kernel

theorem part241 : Box.check 12 1 ⟨884736000,1061683200,5898240000,6094848000,12779520000,13290700800⟩ = true :=
  by decide +kernel

theorem part242 : Box.check 12 1 ⟨707788800,884736000,6094848000,6291456000,12268339200,12779520000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
