module
public import Proofs.Planar.Cylinders

/-! The complete planar classification and counts for a single
choice of data. Period and frequency functions can be supplied
later without changing the line, pulse or cylinder family. -/
public noncomputable section
namespace Tangential

theorem exists_planar_data :
    ∃ (V U : Line) (a μ : ℝ) (φ φplus : Line) (B₂ : ℝ) (Q : Field) (W : ℝ → Field),
      ∀ L k : Line, (Cells.mk V U a μ φ φplus Q W B₂ L k).Planar := by
  obtain ⟨V,U,a,μ,φ,φplus,B,Q,W,h⟩ := exists_variational_family
  refine ⟨V,U,a,μ,φ,φplus,B,Q,W,fun L k => ?_⟩
  obtain ⟨hc,hr,ha,hq,hf⟩ := h L k
  obtain ⟨_,_,hp⟩ := hc.valley_path
  exact hp.planar hr ha hq (fun T ht => (hf T ht).2.1)

/-- Theorem 1.1 and the spectral consequences on p. 20. -/
theorem planar_cells : ∃ c : Cells, c.Planar := by
  obtain ⟨V,U,a,μ,φ,φplus,B,Q,W,h⟩ := exists_planar_data
  exact ⟨_,h 0 0⟩

end Tangential
