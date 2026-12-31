module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row03 : check ⟨6,1198752,1994⟩ = true := by decide +kernel

theorem row04 : check ⟨8,1415489,1816⟩ = true := by decide +kernel

theorem row05 : check ⟨10,1644255,1625⟩ = true := by decide +kernel

end Tangential.Rank
