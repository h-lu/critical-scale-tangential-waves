module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row12 : check ⟨18,2411960,844⟩ = true := by decide +kernel

theorem row13 : check ⟨19,2503818,763⟩ = true := by decide +kernel

theorem row14 : check ⟨20,2589127,687⟩ = true := by decide +kernel

end Tangential.Rank
