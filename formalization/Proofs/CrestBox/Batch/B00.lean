module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part000 : Box.check 23 2 ⟨0,2831155200,0,1572864000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part001 : Box.check 23 2 ⟨0,2831155200,1572864000,3145728000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part002 : Box.check 23 2 ⟨2831155200,5662310400,0,1572864000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part003 : Box.check 23 2 ⟨2831155200,5662310400,1572864000,3145728000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part004 : Box.check 25 0 ⟨0,5662310400,0,3145728000,8178892800,16357785600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
