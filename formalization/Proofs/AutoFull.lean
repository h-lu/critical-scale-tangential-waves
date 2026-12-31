module
public import Proofs.Automatic.Exclude

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ} {c : Cells}

theorem Wall.upper_theory (hg : g.Admissible) (hc : c.Lines) (hr : c.Reduction)
    (hb : c.AmplitudeBound) (ha : 0 < a) (hC : 0 < C)
    (hs : Small fun h => Wall.Selected g A h a C) : UpperTheory g c A := by
  have hl := Wall.Blowup.localization hg hr hb ha hC hs
  exact ⟨Wall.upper hg hc ha hC hs,hl,Wall.Automatic.automatic_of_gap hg hb hC hs hl
    (fun _ hB => Wall.Automatic.exclusion hg hb hl hB)⟩

/-- Theorem 7.4, including the far alternative for all solutions and
all three layer criteria, with one family and one amplitude constant. -/
theorem automatic_scale : ∃ c : Cells, c.Lines ∧ c.AmplitudeBound ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, UpperTheory g c A := by
  obtain ⟨c,hc,hr,hb⟩ := exists_cell_bounds
  refine ⟨c,hc,hb,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  exact ⟨A,Wall.upper_theory hg hc hr hb ha hC hs⟩

end Tangential
