module
public import Proofs.RankFull
public import Proofs.Data.Unique

/-! Proposition 5.3, using the uniform threshold for both statements. -/
public noncomputable section
namespace Tangential
theorem Cells.Lines.unique_data {c : Cells} (hc : c.Lines) : c.TwoData :=
  hc.two_data hc.rank_bounds

theorem Support.two_scalar_data : ∃ c : Cells, c.Lines ∧ c.TwoData := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,hl.unique_data⟩

end Tangential
