module
public import Proofs.Expansion.Finish
public import Proofs.AmplitudeFull

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {a C : ℝ}

theorem Wall.upper (hg : g.Admissible) (hc : c.Lines) (ha : 0 < a) (hC : 0 < C)
    (hs : Small fun h => Wall.Selected g A h a C) : g.Upper c A := by
  refine ⟨⟨a,C,ha,hC,Wall.small_iff.mpr ?_⟩,Wall.Layer.upper hg hC hs,
    Wall.Expansion.upperExpansion hg hc ha hC hs⟩
  exact (Wall.small_iff.mp hs).mono fun _ ht => ht.properties

theorem Wall.upper_localization (hg : g.Admissible) (hc : c.Lines)
    (hr : c.Reduction) (hb : c.AmplitudeBound) :
    ∃ A : ℝ → Field, g.Upper c A ∧ g.Localization c A := by
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  exact ⟨A,Wall.upper hg hc ha hC hs,Wall.Blowup.localization hg hr hb ha hC hs⟩

/-- Proposition 7.1 and Lemmas 7.2–7.3. The selected family and the
universal amplitude bound are shared by all three conclusions. -/
theorem Support.upper_and_localization : ∃ c : Cells, c.Lines ∧ c.AmplitudeBound ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧ g.Localization c A := by
  obtain ⟨c,hc,hr,hb⟩ := exists_cell_bounds
  exact ⟨c,hc,hb,fun _ hg => Wall.upper_localization hg hc hr hb⟩

end Tangential
