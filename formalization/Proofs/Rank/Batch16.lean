module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row48 : check ⟨768,5455694,1500⟩ = true := by decide +kernel

theorem row49 : check ⟨1024,5388531,2189⟩ = true := by decide +kernel

theorem row50 : check ⟨2048,4250010,3000⟩ = true := by decide +kernel

end Tangential.Rank
