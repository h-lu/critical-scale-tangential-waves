module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part014 : Box.check 18 1 ⟨2831155200,3538944000,4718592000,5505024000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part015 : Box.check 18 1 ⟨3538944000,4246732800,4718592000,5505024000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part016 : Box.check 19 0 ⟨2831155200,4246732800,5505024000,6291456000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part017 : Box.check 17 2 ⟨2831155200,3538944000,5505024000,5898240000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part018 : Box.check 17 2 ⟨2831155200,3538944000,5898240000,6291456000,6134169600,8178892800⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
