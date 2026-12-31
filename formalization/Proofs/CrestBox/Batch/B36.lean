module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part211 : Box.check 18 1 ⟨2123366400,2831155200,5505024000,6291456000,10223616000,12268339200⟩ = true :=
  by decide +kernel

theorem part212 : Box.check 18 1 ⟨0,707788800,4718592000,5505024000,12268339200,14313062400⟩ = true :=
  by decide +kernel

theorem part213 : Box.check 18 1 ⟨707788800,1415577600,4718592000,5505024000,12268339200,14313062400⟩ = true :=
  by decide +kernel

theorem part214 : Box.check 19 0 ⟨0,1415577600,4718592000,5505024000,14313062400,16357785600⟩ = true :=
  by decide +kernel

theorem part215 : Box.check 17 2 ⟨0,707788800,5505024000,5898240000,12268339200,14313062400⟩ = true :=
  by decide +kernel

theorem part216 : Box.check 17 2 ⟨0,707788800,5898240000,6291456000,12268339200,14313062400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
