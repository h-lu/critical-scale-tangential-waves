module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part295 : Box.check 18 1 ⟨7785676800,8493465600,4718592000,5505024000,2044723200,4089446400⟩ = true :=
  by decide +kernel

theorem part296 : Box.check 20 2 ⟨7077888000,8493465600,5505024000,6291456000,0,4089446400⟩ = true :=
  by decide +kernel

theorem part297 : Box.check 17 2 ⟨5662310400,6370099200,4718592000,5111808000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part298 : Box.check 15 1 ⟨5662310400,6016204800,5111808000,5505024000,4089446400,5111808000⟩ = true :=
  by decide +kernel

theorem part299 : Box.check 15 1 ⟨6016204800,6370099200,5111808000,5505024000,4089446400,5111808000⟩ = true :=
  by decide +kernel

theorem part300 : Box.check 16 0 ⟨5662310400,6370099200,5111808000,5505024000,5111808000,6134169600⟩ = true :=
  by decide +kernel

theorem part301 : Box.check 18 1 ⟨6370099200,7077888000,4718592000,5505024000,4089446400,6134169600⟩ = true :=
  by decide +kernel

theorem part302 : Box.check 19 0 ⟨5662310400,7077888000,4718592000,5505024000,6134169600,8178892800⟩ = true :=
  by decide +kernel

theorem part303 : Box.check 20 2 ⟨5662310400,7077888000,5505024000,6291456000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part304 : Box.check 21 1 ⟨7077888000,8493465600,4718592000,6291456000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part305 : Box.check 21 1 ⟨8493465600,9909043200,3145728000,4718592000,0,4089446400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
