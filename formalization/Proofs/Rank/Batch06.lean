module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row18 : check ⟨24,2862214,447⟩ = true := by decide +kernel

theorem row19 : check ⟨25,2914073,403⟩ = true := by decide +kernel

theorem row20 : check ⟨26,3001561,372⟩ = true := by decide +kernel

end Tangential.Rank
