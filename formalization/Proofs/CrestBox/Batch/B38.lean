module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part224 : Box.check 13 0 ⟨707788800,1061683200,5701632000,5898240000,12779520000,13290700800⟩ = true :=
  by decide +kernel

theorem part225 : Box.check 15 1 ⟨1061683200,1415577600,5505024000,5898240000,12268339200,13290700800⟩ = true :=
  by decide +kernel

theorem part226 : Box.check 16 0 ⟨707788800,1415577600,5505024000,5898240000,13290700800,14313062400⟩ = true :=
  by decide +kernel

theorem part227 : Box.check 12 1 ⟨707788800,884736000,5898240000,6094848000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part228 : Box.check 9 1 ⟨884736000,973209600,5898240000,5996544000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part229 : Box.check 8 2 ⟨973209600,1061683200,5898240000,5947392000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part230 : Box.check 8 2 ⟨973209600,1061683200,5947392000,5996544000,12268339200,12523929600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
