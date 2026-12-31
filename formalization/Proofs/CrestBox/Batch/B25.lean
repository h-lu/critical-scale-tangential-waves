module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part155 : Box.check 13 0 ⟨1769472000,2123366400,5505024000,5701632000,9712435200,10223616000⟩ = true :=
  by decide +kernel

theorem part156 : Box.check 13 0 ⟨1769472000,2123366400,5701632000,5898240000,9201254400,9712435200⟩ = true :=
  by decide +kernel

theorem part157 : Box.check 13 0 ⟨1769472000,2123366400,5701632000,5898240000,9712435200,10223616000⟩ = true :=
  by decide +kernel

theorem part158 : Box.check 16 0 ⟨1415577600,2123366400,5898240000,6291456000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part159 : Box.check 15 1 ⟨1415577600,1769472000,5898240000,6291456000,9201254400,10223616000⟩ = true :=
  by decide +kernel

theorem part160 : Box.check 13 0 ⟨1769472000,2123366400,5898240000,6094848000,9201254400,9712435200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
