module
public import Proofs.PhaseProjection.Finish
public import Proofs.Endpoint.Finish
public import Proofs.UpperFull
public import Proofs.Frequency.Choice

/-! The integrated phase, including the endpoint asymptotics and the first physical shift. -/
public noncomputable section
namespace Tangential
open Set

theorem Support.phase_integral : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → g.Endpoint c ∧
      ∃ A : ℝ → Field, g.Upper c A ∧ ∀ I₀ ∈ Ioo 0 (g.Imax c),
        ∃ p : Approximation, p.Realization g c A I₀ ∧ g.FirstShift c p := by
  obtain ⟨c,F,P,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ⟨h.endpoint hg,?_⟩⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper hg h.lines ha hC hs
  refine ⟨A,hu,fun _ hi => ?_⟩
  obtain ⟨d⟩ := PhaseBuild.build h hg hu hi
  exact ⟨d.approx,PhaseReference.realization d,PhaseProjection.first_shift d⟩

end Tangential
