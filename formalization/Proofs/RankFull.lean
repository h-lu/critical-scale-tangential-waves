module
public import Proofs.Rank.Average

/-! Lemma 5.2 for the two full continua and the two mixture classes. -/
public noncomputable section
namespace Tangential
open Rank

theorem Cells.Lines.rank_bounds {c : Cells} (hc : c.Lines) : c.RankBounds := by
  obtain ⟨hp,h₀,γ,hγ,_,ht⟩ := extremes hc
  refine ⟨hp,1/250,by norm_num,⟨3/2,h₀⟩,⟨γ,hγ,ht⟩,?_,?_⟩
  · intro v hv
    obtain ⟨hn,z,hz⟩ := hull_section hc hv
    exact ⟨z,hz.test hc hn⟩
  · intro v u hv hu
    obtain ⟨hn,z,hz⟩ := hull_section hc hv
    obtain ⟨hm,y,hy⟩ := hull_section hc hu
    exact ⟨(z+y)/2,(hz.midpoint hy hn hm).test hc (hn.midpoint hm)⟩

theorem Support.rank_one_inequalities : ∃ c : Cells, c.Lines ∧ c.RankBounds := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,hl.rank_bounds⟩

end Tangential
