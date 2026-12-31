module
public import Proofs.StressIso.Isomorphism
public import Proofs.Conormal.Kernel

/-! Lemma 4.1 and Proposition 4.2 for the same planar family. -/
public noncomputable section
namespace Tangential

theorem Cells.Planar.stress_linearization {c : Cells} (hc : c.Planar) : c.StressLinearization := by
  refine ⟨fun W T hw => ?_,fun _ hw => Conormal.pulse_kernel hc hw⟩
  obtain ⟨b⟩ := Galerkin.frame hc.1 hw.2.1
  have h := Conormal.orbit (Ends.facts hc hw)
  exact StressGraph.isomorphism b (h.core hc.1) h

theorem Support.stress_linearization : ∃ c : Cells, c.Lines ∧ c.ConvexKernel ∧
    c.StressLinearization := by
  obtain ⟨c,h⟩ := stress_period_and_twists
  exact ⟨c,h.1.1,Conormal.convex_kernel h.1,h.1.stress_linearization⟩

end Tangential
