module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part258 : Box.check 9 1 ⟨1150156800,1238630400,6094848000,6193152000,12268339200,12523929600⟩ = true :=
  by decide +kernel

theorem part259 : Box.check 10 0 ⟨1061683200,1238630400,6094848000,6193152000,12523929600,12779520000⟩ = true :=
  by decide +kernel

theorem part260 : Box.check 11 2 ⟨1061683200,1238630400,6193152000,6291456000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part261 : Box.check 12 1 ⟨1238630400,1415577600,6094848000,6291456000,12268339200,12779520000⟩ = true :=
  by decide +kernel

theorem part262 : Box.check 13 0 ⟨1061683200,1415577600,6094848000,6291456000,12779520000,13290700800⟩ = true :=
  by decide +kernel

theorem part263 : Box.check 16 0 ⟨707788800,1415577600,5898240000,6291456000,13290700800,14313062400⟩ = true :=
  by decide +kernel

theorem part264 : Box.check 19 0 ⟨0,1415577600,5505024000,6291456000,14313062400,16357785600⟩ = true :=
  by decide +kernel

theorem part265 : Box.check 21 1 ⟨1415577600,2831155200,4718592000,6291456000,12268339200,16357785600⟩ = true :=
  by decide +kernel

theorem part266 : Box.check 24 1 ⟨2831155200,5662310400,3145728000,6291456000,8178892800,16357785600⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
