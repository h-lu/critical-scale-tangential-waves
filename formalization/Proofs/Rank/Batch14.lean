module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row42 : check ⟨432,5268129,1500⟩ = true := by decide +kernel

theorem row43 : check ⟨448,5342321,1500⟩ = true := by decide +kernel

theorem row44 : check ⟨480,5349173,1500⟩ = true := by decide +kernel

end Tangential.Rank
