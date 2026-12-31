module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row06 : check ⟨12,1760160,1419⟩ = true := by decide +kernel

theorem row07 : check ⟨13,1876117,1318⟩ = true := by decide +kernel

theorem row08 : check ⟨14,1990596,1217⟩ = true := by decide +kernel

end Tangential.Rank
