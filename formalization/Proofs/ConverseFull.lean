module
public import Proofs.RecoverSize.Finish

/-! Physical recovery on the very same wave family as in the existence theorem. -/
public noncomputable section
namespace Tangential
open Set

theorem converse_near_waves : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, UpperTheory g c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ b : Waves, RecoveredFamily g c A I₀ b := by
  obtain ⟨c,F,T,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper_theory hg h.lines h.planar.2.1 h.planar.2.2.1 ha hC hs
  refine ⟨A,hu,fun _ hi => ?_⟩
  obtain ⟨d⟩ := PhaseBuild.build h hg hu.1 hi
  exact ⟨WaveParam.waves d,RecoverSize.recovered d hu.2.1⟩

end Tangential
