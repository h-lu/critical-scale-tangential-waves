module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part161 : Box.check 13 0 ⟨1769472000,2123366400,5898240000,6094848000,9712435200,10223616000⟩ = true :=
  by decide +kernel

theorem part162 : Box.check 13 0 ⟨1769472000,2123366400,6094848000,6291456000,9201254400,9712435200⟩ = true :=
  by decide +kernel

theorem part163 : Box.check 13 0 ⟨1769472000,2123366400,6094848000,6291456000,9712435200,10223616000⟩ = true :=
  by decide +kernel

theorem part164 : Box.check 15 1 ⟨2123366400,2477260800,5505024000,5898240000,8178892800,9201254400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
