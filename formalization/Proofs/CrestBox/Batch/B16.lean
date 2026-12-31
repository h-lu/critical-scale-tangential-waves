module
public import Proofs.CrestBox.Tree

/-! Bounded subdivisions for the dilation signs. Each conclusion is a check
on an explicit closed subbox, with at most 128 terminal boxes. -/
public section
namespace Tangential.CrestBox
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem part105 : Box.check 9 1 ⟨1061683200,1150156800,5898240000,5996544000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part106 : Box.check 9 1 ⟨1150156800,1238630400,5898240000,5996544000,11757158400,12012748800⟩ = true :=
  by decide +kernel

theorem part107 : Box.check 9 1 ⟨1061683200,1150156800,5898240000,5996544000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part108 : Box.check 8 2 ⟨1150156800,1238630400,5898240000,5947392000,12012748800,12268339200⟩ = true :=
  by decide +kernel

theorem part109 : Box.check 8 2 ⟨1150156800,1238630400,5947392000,5996544000,12012748800,12268339200⟩ = true :=
  by decide +kernel

end Tangential.CrestBox
