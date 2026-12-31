module
public import Proofs.TwistTest.Span
public import Proofs.TwistsFull
public import Proofs.WholeGap.Orthogonal
public import Proofs.Direction.Existence

/-! Lemma 12.1 for the full weak form domains, including the characterization of the periodic kernel. -/
public noncomputable section
namespace Tangential
open Set Deformation DeformMove

theorem Cells.Planar.deformation {c : Cells} (hc : c.Planar) : SpectralDeformation c := by
  refine ⟨direction_exists hc, WholeGap.orthogonal hc, ?_, gap hc⟩
  intro W Z hu hz η hη
  constructor
  · intro h
    have hq := hc.2.2.2.1
    obtain ⟨a,rfl⟩ := (hq.2.2.2.2.2 _ h).1
    obtain ⟨Y,hy⟩ := unit_pulse hc.1 hq
    rw [shifted hc ((hq.2.1 _).mpr rfl).1.1 hy a hz]
    exact DeformTest.pulse_counts hc hy hη a
  · intro T hl β
    obtain ⟨F,hF,a,rfl⟩ := centered_wave hc hu hl
    obtain ⟨Y,hy⟩ := unit_wave hc.1.isUpper hF
    rw [shifted hc hF.1 hy a hz]
    exact TwistTest.period_counts hc hF hy hη a β

theorem Support.frozen_deformation : ∃ c : Cells, c.CellTheory ∧
    Deformation.SpectralDeformation c := by
  obtain ⟨c,F,P,h⟩ := action_data
  exact ⟨c,h.theory,h.planar.deformation⟩

end Tangential
