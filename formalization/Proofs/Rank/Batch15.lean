module
public import Proofs.Rank.Machine

/-! The rate data come from section-cone.tsv, rounded outward. -/
public section
namespace Tangential.Rank
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem row45 : check ⟨512,5451069,1500⟩ = true := by decide +kernel

theorem row46 : check ⟨576,5405046,1500⟩ = true := by decide +kernel

theorem row47 : check ⟨640,5480619,1500⟩ = true := by decide +kernel

end Tangential.Rank
