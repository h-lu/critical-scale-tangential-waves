module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part306 : Box.check 21 1 ⟨9909043200,11324620800,3145728000,4718592000,0,4089446400⟩ = true :=
  by decide +kernel

theorem part307 : Box.check 22 0 ⟨8493465600,11324620800,3145728000,4718592000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part308 : Box.check 23 2 ⟨8493465600,11324620800,4718592000,6291456000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part309 : Box.check 25 0 ⟨5662310400,11324620800,3145728000,6291456000,8178892800,16357785600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
