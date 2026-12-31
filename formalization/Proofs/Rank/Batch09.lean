module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row27 : check ⟨128,4306250,1500⟩ = true := by decide +kernel

theorem row28 : check ⟨160,4529941,1500⟩ = true := by decide +kernel

theorem row29 : check ⟨192,4717531,1500⟩ = true := by decide +kernel

end Tangential.Rank
