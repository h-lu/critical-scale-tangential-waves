module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row39 : check ⟨384,5217392,1500⟩ = true := by decide +kernel

theorem row40 : check ⟨400,5237820,1500⟩ = true := by decide +kernel

theorem row41 : check ⟨416,5254656,1500⟩ = true := by decide +kernel

end Tangential.Rank
