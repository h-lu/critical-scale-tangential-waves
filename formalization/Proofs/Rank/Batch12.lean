module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row36 : check ⟨336,5132044,1500⟩ = true := by decide +kernel

theorem row37 : check ⟨352,5164771,1500⟩ = true := by decide +kernel

theorem row38 : check ⟨368,5193129,1500⟩ = true := by decide +kernel

end Tangential.Rank
