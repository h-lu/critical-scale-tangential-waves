module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part100 : Box.check 11 2 ⟨1061683200,1238630400,5996544000,6094848000,11245977600,11757158400⟩ = true :=
  by decide +kernel

theorem part101 : Box.check 10 0 ⟨1238630400,1415577600,5898240000,5996544000,11245977600,11501568000⟩ = true :=
  by decide +kernel

theorem part102 : Box.check 10 0 ⟨1238630400,1415577600,5898240000,5996544000,11501568000,11757158400⟩ = true :=
  by decide +kernel

theorem part103 : Box.check 10 0 ⟨1238630400,1415577600,5996544000,6094848000,11245977600,11501568000⟩ = true :=
  by decide +kernel

theorem part104 : Box.check 10 0 ⟨1238630400,1415577600,5996544000,6094848000,11501568000,11757158400⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
