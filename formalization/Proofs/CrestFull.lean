module
public import Proofs.Crest.TestGap
public import Proofs.SignsFull
public import Proofs.RankFull

/-! Proposition 3.4 on the weak Neumann form domain for both waves and pulses. -/
public noncomputable section
namespace Tangential

theorem Cells.Lines.crest_gap {c : Cells} (hc : c.Lines) : c.CrestGap := by
  intro W hw f k
  have h := Crest.law hc hw
  have hs : c.Section f := ⟨_,hc.normalized hw.positive,0,fun _ => rfl⟩
  obtain ⟨_,ε,hε,_,_,hsec,_⟩ := hc.rank_bounds
  obtain ⟨γ,hγ⟩ := hsec f hs
  exact h.coercive (hc.dilation_signs W hw) hε hγ

theorem Support.crest_coercivity : ∃ c : Cells, c.Lines ∧ c.CrestGap := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,hl.crest_gap⟩

end Tangential
