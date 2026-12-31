module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row15 : check ⟨21,2667631,617⟩ = true := by decide +kernel

theorem row16 : check ⟨22,2739246,554⟩ = true := by decide +kernel

theorem row17 : check ⟨23,2804040,498⟩ = true := by decide +kernel

end Tangential.Rank
