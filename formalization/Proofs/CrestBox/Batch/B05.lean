module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part034 : Box.check 19 0 ⟨0,1415577600,3932160000,4718592000,10223616000,12268339200⟩ = true :=
  by decide +kernel

theorem part035 : Box.check 20 2 ⟨1415577600,2831155200,3145728000,3932160000,8178892800,12268339200⟩ = true :=
  by decide +kernel

theorem part036 : Box.check 18 1 ⟨1415577600,2123366400,3932160000,4718592000,8178892800,10223616000⟩ = true :=
  by decide +kernel

theorem part037 : Box.check 18 1 ⟨2123366400,2831155200,3932160000,4718592000,8178892800,10223616000⟩ = true :=
  by decide +kernel

theorem part038 : Box.check 19 0 ⟨1415577600,2831155200,3932160000,4718592000,10223616000,12268339200⟩ = true :=
  by decide +kernel

theorem part039 : Box.check 22 0 ⟨0,2831155200,3145728000,4718592000,12268339200,16357785600⟩ = true :=
  by decide +kernel

theorem part040 : Box.check 19 0 ⟨0,1415577600,4718592000,5505024000,8178892800,10223616000⟩ = true :=
  by decide +kernel

theorem part041 : Box.check 18 1 ⟨0,707788800,4718592000,5505024000,10223616000,12268339200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
