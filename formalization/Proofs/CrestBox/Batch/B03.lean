module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part019 : Box.check 18 1 ⟨3538944000,4246732800,5505024000,6291456000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part020 : Box.check 18 1 ⟨4246732800,4954521600,4718592000,5505024000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part021 : Box.check 17 2 ⟨4954521600,5662310400,4718592000,5111808000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part022 : Box.check 16 0 ⟨4954521600,5662310400,5111808000,5505024000,4089446400,5111808000⟩ = true :=
  by decide +kernel

theorem part023 : Box.check 16 0 ⟨4954521600,5662310400,5111808000,5505024000,5111808000,6134169600⟩ = true :=
  by decide +kernel

theorem part024 : Box.check 19 0 ⟨4246732800,5662310400,4718592000,5505024000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part025 : Box.check 17 2 ⟨4246732800,4954521600,5505024000,5898240000,4089446400,6134169600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
