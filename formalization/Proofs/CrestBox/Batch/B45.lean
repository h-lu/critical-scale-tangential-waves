module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part276 : Box.check 12 1 ⟨6193152000,6370099200,5111808000,5308416000,3578265600,4089446400⟩ = true :=
  by decide +kernel

theorem part277 : Box.check 14 2 ⟨6016204800,6370099200,5308416000,5505024000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part278 : Box.check 16 0 ⟨6370099200,7077888000,4718592000,5111808000,2044723200,3067084800⟩ = true :=
  by decide +kernel

theorem part279 : Box.check 15 1 ⟨6370099200,6723993600,4718592000,5111808000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part280 : Box.check 14 2 ⟨6723993600,7077888000,4718592000,4915200000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part281 : Box.check 12 1 ⟨6723993600,6900940800,4915200000,5111808000,3067084800,3578265600⟩ = true :=
  by decide +kernel

theorem part282 : Box.check 12 1 ⟨6900940800,7077888000,4915200000,5111808000,3067084800,3578265600⟩ = true :=
  by decide +kernel

theorem part283 : Box.check 13 0 ⟨6723993600,7077888000,4915200000,5111808000,3578265600,4089446400⟩ = true :=
  by decide +kernel

theorem part284 : Box.check 16 0 ⟨6370099200,7077888000,5111808000,5505024000,2044723200,3067084800⟩ = true :=
  by decide +kernel

theorem part285 : Box.check 13 0 ⟨6370099200,6723993600,5111808000,5308416000,3067084800,3578265600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
