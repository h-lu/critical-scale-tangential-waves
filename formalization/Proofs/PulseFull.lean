module
public import Proofs.Transfer.Classification
public import Proofs.RankFull

/-! The full pulse clause of Theorem 1.1 with the physical line data.
The periodic family, inverse stress map and frequency fields are free here. -/
public noncomputable section
namespace Tangential

theorem exists_lines_pulse :
    ∃ (V U : Line) (a μ : ℝ) (φ φplus : Line) (B₂ : ℝ) (Q : Field),
      ∀ (W : ℝ → Field) (L k : Line),
        let c : Cells := ⟨V,U,a,μ,φ,φplus,Q,W,B₂,L,k⟩
        c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧ c.PulseStatement := by
  obtain ⟨V,U,a,μ,φ,φplus,B,h⟩ := exists_lines_bounds
  have hc := (h 0 0 0 0).1
  obtain ⟨w,hw⟩ := hc.exists_pulse
  obtain ⟨Q,hQ,hz,_⟩ := hw.translate_centered hc.isUpper
  refine ⟨V,U,a,μ,φ,φplus,B,Q,fun W L k => ?_⟩
  obtain ⟨hl,hr,ha⟩ := h Q W L k
  exact ⟨hl,hr,ha,hl.pulse_statement hl.rank_bounds hQ hz⟩

end Tangential

