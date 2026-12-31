module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row21 : check ⟨28,3120380,327⟩ = true := by decide +kernel

theorem row22 : check ⟨32,3272704,400⟩ = true := by decide +kernel

theorem row23 : check ⟨40,3364357,550⟩ = true := by decide +kernel

end Tangential.Rank
