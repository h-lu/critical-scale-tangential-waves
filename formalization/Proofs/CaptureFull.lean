module
public import Proofs.CapFinish.Select
public import Proofs.AutoFull

/-! Capture by one smooth periodic symplectic coordinate map for both neighborhoods. -/
public noncomputable section
namespace Tangential
open Set

theorem Support.capture : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ p : Approximation,
        p.Realization g c A I₀ ∧ p.SectionIdentity g I₀ ∧ p.Capture g A I₀ := by
  obtain ⟨c,F,T,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper_theory hg h.lines h.planar.2.1 h.planar.2.2.1 ha hC hs
  refine ⟨A,hu.1,fun _ hi => ?_⟩
  obtain ⟨d⟩ := PhaseBuild.build h hg hu.1 hi
  exact ⟨d.approx,PhaseReference.realization d,PhaseSection.identity d,CapFinish.capture d hu.2.1⟩

end Tangential
