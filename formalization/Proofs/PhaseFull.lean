module
public import Proofs.PhaseSection.Finish
public import Proofs.UpperFull
public import Proofs.Frequency.Choice

/-! A common all-orders wave and section in the frozen physical and action coordinates. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology

theorem Support.phase_realization : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ p : Approximation,
        p.Realization g c A I₀ ∧ p.SectionIdentity g I₀ := by
  obtain ⟨c,F,P,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper hg h.lines ha hC hs
  refine ⟨A,hu,fun _ hi => ?_⟩
  obtain ⟨d⟩ := PhaseBuild.build h hg hu hi
  exact ⟨d.approx,PhaseReference.realization d,PhaseSection.identity d⟩

end Tangential
