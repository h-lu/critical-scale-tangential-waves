module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part026 : Box.check 17 2 ⟨4246732800,4954521600,5898240000,6291456000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part027 : Box.check 15 1 ⟨4954521600,5308416000,5505024000,5898240000,4089446400,5111808000⟩ = true :=
  by decide +kernel

theorem part028 : Box.check 15 1 ⟨5308416000,5662310400,5505024000,5898240000,4089446400,5111808000⟩ = true :=
  by decide +kernel

theorem part029 : Box.check 16 0 ⟨4954521600,5662310400,5505024000,5898240000,5111808000,6134169600⟩ = true :=
  by decide +kernel

theorem part030 : Box.check 17 2 ⟨4954521600,5662310400,5898240000,6291456000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part031 : Box.check 19 0 ⟨4246732800,5662310400,5505024000,6291456000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part032 : Box.check 20 2 ⟨0,1415577600,3145728000,3932160000,8178892800,12268339200⟩ = true :=
  by decide +kernel

theorem part033 : Box.check 19 0 ⟨0,1415577600,3932160000,4718592000,8178892800,10223616000⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
