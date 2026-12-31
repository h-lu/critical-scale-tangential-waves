module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part093 : Box.check 14 2 ⟨1061683200,1415577600,6094848000,6291456000,10223616000,11245977600⟩ = true :=
  by decide +kernel

theorem part094 : Box.check 13 0 ⟨707788800,1061683200,5898240000,6094848000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part095 : Box.check 12 1 ⟨707788800,884736000,5898240000,6094848000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part096 : Box.check 11 2 ⟨884736000,1061683200,5898240000,5996544000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part097 : Box.check 11 2 ⟨884736000,1061683200,5996544000,6094848000,11757158400,12268339200⟩ = true :=
  by decide +kernel

theorem part098 : Box.check 14 2 ⟨707788800,1061683200,6094848000,6291456000,11245977600,12268339200⟩ = true :=
  by decide +kernel

theorem part099 : Box.check 11 2 ⟨1061683200,1238630400,5898240000,5996544000,11245977600,11757158400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
