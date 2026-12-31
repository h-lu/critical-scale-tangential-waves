module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part267 : Box.check 25 0 ⟨5662310400,11324620800,0,3145728000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part268 : Box.check 25 0 ⟨5662310400,11324620800,0,3145728000,8178892800,16357785600⟩ = true :=
  by decide +kernel

theorem part269 : Box.check 23 2 ⟨5662310400,8493465600,3145728000,4718592000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part270 : Box.check 19 0 ⟨5662310400,7077888000,4718592000,5505024000,0,2044723200⟩ = true :=
  by decide +kernel

theorem part271 : Box.check 17 2 ⟨5662310400,6370099200,4718592000,5111808000,2044723200,4089446400⟩ = true :=
  by decide +kernel

theorem part272 : Box.check 16 0 ⟨5662310400,6370099200,5111808000,5505024000,2044723200,3067084800⟩ = true :=
  by decide +kernel

theorem part273 : Box.check 15 1 ⟨5662310400,6016204800,5111808000,5505024000,3067084800,4089446400⟩ = true :=
  by decide +kernel

theorem part274 : Box.check 13 0 ⟨6016204800,6370099200,5111808000,5308416000,3067084800,3578265600⟩ = true :=
  by decide +kernel

theorem part275 : Box.check 12 1 ⟨6016204800,6193152000,5111808000,5308416000,3578265600,4089446400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
