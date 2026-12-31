module
public import Proofs.CrestBox.Cover
public import Proofs.CrestBox.Whole

/-! Lemma 3.3 on both sides of the cutoff shared with Appendix A. -/
public noncomputable section
namespace Tangential

theorem Cells.Lines.dilation_signs {c : Cells} (hc : c.Lines) : c.DilationSigns := by
  intro W hw f k T s hs
  have h := Crest.law hc hw
  have ht : (Crest.point c (crest (c.normalized W)) (crestK (c.normalized W)) s).R < 0 ∧
      0 < (Crest.point c (crest (c.normalized W)) (crestK (c.normalized W)) s).D := by
    rcases le_total (s^2) 3 with hx|hx
    · exact (CrestBox.initial h hs hx).certified CrestBox.whole
    exact h.tail hs hx
  exact h.signs hs ht.1 ht.2

theorem Support.crest_signs : ∃ c : Cells, c.Lines ∧ c.DilationSigns := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,hl.dilation_signs⟩

end Tangential
