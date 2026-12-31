module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row33 : check ⟨288,5004628,1500⟩ = true := by decide +kernel

theorem row34 : check ⟨304,5052293,1500⟩ = true := by decide +kernel

theorem row35 : check ⟨320,5094655,1500⟩ = true := by decide +kernel

end Tangential.Rank
