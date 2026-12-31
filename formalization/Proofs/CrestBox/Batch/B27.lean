module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part165 : Box.check 15 1 ⟨2477260800,2831155200,5505024000,5898240000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part166 : Box.check 16 0 ⟨2123366400,2831155200,5505024000,5898240000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part167 : Box.check 15 1 ⟨2123366400,2477260800,5898240000,6291456000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part168 : Box.check 15 1 ⟨2477260800,2831155200,5898240000,6291456000,8178892800,9201254400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
