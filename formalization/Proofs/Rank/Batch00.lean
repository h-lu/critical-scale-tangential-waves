module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row00 : check ⟨0,672838,2407⟩ = true := by decide +kernel

theorem row01 : check ⟨2,824703,2290⟩ = true := by decide +kernel

theorem row02 : check ⟨4,1000510,2152⟩ = true := by decide +kernel

end Tangential.Rank
