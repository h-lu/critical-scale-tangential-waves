module
public import Proofs.PairLimit.Uniform
public import Proofs.UpperFull
public import Proofs.Frequency.Choice

/-! The Gaussian oscillation theorem with a common window and two-solution cost. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Real Wall
open scoped ContDiff Topology

variable {g : Geometry} {c : Cells} {A : ℝ → Field}

theorem Geometry.oscillation (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) :
    g.Oscillation c A := by
  intro ξ hξ B hB
  obtain ⟨δ,C,hδ,hC,hw⟩ := ThreeModes.window hc hg hu hξ hB
  obtain ⟨D,_,hp⟩ := PairLimit.uniform hc hg hu hξ hB
  refine ⟨δ,max C D,hδ,lt_max_of_lt_left hC,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp hw,small_iff.mp hp] with h hs hh
  refine ⟨hs.1,fun u hv => hs.2 u hv _ (le_max_left _ _),fun u v hv hv' y => ?_⟩
  exact (hh u v hv hv' y).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right C D) hv.1.1.le)) (sqrt_nonneg _))

theorem gaussian_oscillation : ∃ c : Cells, c.Lines ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field,
      g.Upper c A ∧ g.Oscillation c A := by
  obtain ⟨c,F,P,h⟩ := action_data
  refine ⟨c,h.lines,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper hg h.lines ha hC hs
  exact ⟨A,hu,Geometry.oscillation h.planar hg hu⟩

end Tangential
