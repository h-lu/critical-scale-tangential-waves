module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part286 : Box.check 13 0 ⟨6370099200,6723993600,5111808000,5308416000,3578265600,4089446400⟩ = true :=
  by decide +kernel

theorem part287 : Box.check 14 2 ⟨6370099200,6723993600,5308416000,5505024000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part288 : Box.check 15 1 ⟨6723993600,7077888000,5111808000,5505024000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part289 : Box.check 20 2 ⟨5662310400,7077888000,5505024000,6291456000,0,4089446400⟩ = true :=
  by decide +kernel

theorem part290 : Box.check 19 0 ⟨7077888000,8493465600,4718592000,5505024000,0,2044723200⟩ = true :=
  by decide +kernel

theorem part291 : Box.check 15 1 ⟨7077888000,7431782400,4718592000,5111808000,2044723200,3067084800⟩ = true :=
  by decide +kernel

theorem part292 : Box.check 15 1 ⟨7431782400,7785676800,4718592000,5111808000,2044723200,3067084800⟩ = true :=
  by decide +kernel

theorem part293 : Box.check 16 0 ⟨7077888000,7785676800,4718592000,5111808000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part294 : Box.check 17 2 ⟨7077888000,7785676800,5111808000,5505024000,2044723200,4089446400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
