module
public import Proofs.SelectionFull
public import Proofs.PhaseIntegralFull
public import Proofs.FrozenFull
public import Proofs.OscillationFull
public import Proofs.SeparatedFull

/-! Joint theorem with one cell theory and, for each admissible geometry,
one upper state and one family realizing all of the action intervals. -/
public noncomputable section
namespace Tangential

theorem critical_scale_tangential_waves : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible →
      ∃ (A : ℝ → Field) (b : ℝ → Waves), DomainTheory g c A b := by
  obtain ⟨c,F,T,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper_theory hg h.lines h.planar.2.1 h.planar.2.2.1 ha hC hs
  obtain ⟨b,hb⟩ := h.family hg hu.1
  refine ⟨A,b,hu,h.endpoint hg,h.frozen g hg,fun I₀ hi => ?_,
    h.selection hg hu.2.1 hb,Geometry.oscillation h.planar hg hu.1,Refined.spacing h.planar hg hu.1⟩
  obtain ⟨d,he⟩ := hb I₀ hi
  rw [he]
  refine ⟨RecoverSize.recovered d hu.2.1,PhaseProjection.first_shift d,fun P hP => ?_⟩
  obtain ⟨_,hc,ht,_⟩ := (WaveCircle.separated d).2 P hP
  exact ⟨hc,ht⟩

end Tangential
