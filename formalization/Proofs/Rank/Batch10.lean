module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row30 : check ⟨224,4873182,1500⟩ = true := by decide +kernel

theorem row31 : check ⟨256,4891945,1500⟩ = true := by decide +kernel

theorem row32 : check ⟨272,4951305,1500⟩ = true := by decide +kernel

end Tangential.Rank
