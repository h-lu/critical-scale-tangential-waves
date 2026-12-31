module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part005 : Box.check 23 2 ⟨0,2831155200,3145728000,4718592000,0,8178892800⟩ = true :=
  by decide +kernel

theorem part006 : Box.check 22 0 ⟨0,2831155200,4718592000,6291456000,0,4089446400⟩ = true :=
  by decide +kernel

theorem part007 : Box.check 21 1 ⟨0,1415577600,4718592000,6291456000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part008 : Box.check 20 2 ⟨1415577600,2831155200,4718592000,5505024000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part009 : Box.check 20 2 ⟨1415577600,2831155200,5505024000,6291456000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part010 : Box.check 22 0 ⟨2831155200,5662310400,3145728000,4718592000,0,4089446400⟩ = true :=
  by decide +kernel

theorem part011 : Box.check 22 0 ⟨2831155200,5662310400,3145728000,4718592000,4089446400,8178892800⟩ = true :=
  by decide +kernel

theorem part012 : Box.check 22 0 ⟨2831155200,5662310400,4718592000,6291456000,0,4089446400⟩ = true :=
  by decide +kernel

theorem part013 : Box.check 19 0 ⟨2831155200,4246732800,4718592000,5505024000,4089446400,6134169600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
