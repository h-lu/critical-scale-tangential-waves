module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part129 : Box.check 10 0 ⟨1238630400,1415577600,6094848000,6193152000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part130 : Box.check 10 0 ⟨1238630400,1415577600,6193152000,6291456000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part131 : Box.check 10 0 ⟨1238630400,1415577600,6193152000,6291456000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part132 : Box.check 16 0 ⟨1415577600,2123366400,4718592000,5111808000,8178892800,9201254400⟩ = true :=
  by decide +kernel

theorem part133 : Box.check 15 1 ⟨1415577600,1769472000,4718592000,5111808000,9201254400,10223616000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
