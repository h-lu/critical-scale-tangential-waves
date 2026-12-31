module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row24 : check ⟨48,3527780,700⟩ = true := by decide +kernel

theorem row25 : check ⟨64,3812347,1000⟩ = true := by decide +kernel

theorem row26 : check ⟨96,4047721,1500⟩ = true := by decide +kernel

end Tangential.Rank
