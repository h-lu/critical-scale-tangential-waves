module
public import Proofs.PowerMatch.Varying
public import Proofs.SectionCut.Sections
public import Proofs.ModeGaussian.Uniform
public import Proofs.UpperFull
public import Proofs.Frequency.Choice

/-! Physical same-level comparison, including the mode marking and all varying indices. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {g : Geometry} {c : Cells} {A : ℝ → Field}

theorem Geometry.sameLevel (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) :
    g.SameLevel c A := by
  intro B hB h u hs
  refine ⟨SectionCut.sections hc hg hu hB hs,fun R hr => ?_⟩
  exact ⟨ReflectLevel.eventually_fixed hg hs hr,PowerMatch.varying hc hg hu hB hs hr,
    fun _ hξ _ hj => ModeGaussian.marked hc hg hu hB hs hr hξ hj⟩

theorem Support.physical_levels : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧ g.SameLevel c A := by
  obtain ⟨c,F,P,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper hg h.lines ha hC hs
  exact ⟨A,hu,Geometry.sameLevel h.planar hg hu⟩

end Tangential
