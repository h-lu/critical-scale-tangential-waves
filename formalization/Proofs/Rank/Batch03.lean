module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row09 : check ⟨15,2102434,1119⟩ = true := by decide +kernel

theorem row10 : check ⟨16,2210554,1023⟩ = true := by decide +kernel

theorem row11 : check ⟨17,2313997,931⟩ = true := by decide +kernel

end Tangential.Rank
