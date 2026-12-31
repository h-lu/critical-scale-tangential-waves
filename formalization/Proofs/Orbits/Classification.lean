module
public import Proofs.Orbits.Cycle

/-! Reduction of the plane classification to cycles with the Gaussian
maximum at zero. No assumption on the family indexed by period enters. -/
public noncomputable section
namespace Tangential
open Set
variable {c : Cells} {W Z U : Field} {T L : ℝ}

lemma Cycle.bounds (h : Cycle c W T) (hc : c.Lines) (a : ℝ) :
    c.signal W a ∈ Icc (c.signal W (T/2)) (c.signal W 0) := by
  have ht := h.least.1
  have hp := h.least.2.1.signal hc
  have hm := (h.strict hc).antitoneOn
  have hem (z) (hz : z ∈ Icc 0 (T/2)) :
      c.signal W z ∈ Icc (c.signal W (T/2)) (c.signal W 0) :=
    ⟨hm hz ⟨(half_pos ht).le,le_rfl⟩ hz.2,hm ⟨le_rfl,(half_pos ht).le⟩ hz hz.1⟩
  obtain ⟨z,hz,he⟩ := hp.exists_mem_Ico ht a 0
  rw [zero_add] at hz
  rw [he]
  rcases le_total z (T/2) with h1|h1
  · exact hem z ⟨hz.1,h1⟩
  have hh := hp (z-T)
  rw [sub_add_cancel] at hh
  rw [hh,← h.even.signal hc (z-T)]
  exact hem _ ⟨neg_nonneg.mpr (sub_nonpos.mpr hz.2.le),by linarith only [h1]⟩

lemma Cycle.translate_unique (h : Cycle c W T) (hc : c.Lines) (k : Cycle c Z L)
    (ht : Translate W Z) : W = Z ∧ T = L := by
  obtain ⟨a,rfl⟩ := ht
  apply h.peak_unique hc k
  have hl := (h.bounds hc (-a)).2
  rw [hc.signal_shift,neg_add_cancel] at hl
  exact le_antisymm (by rw [hc.signal_shift,zero_add]; exact (k.bounds hc a).2) hl

lemma Least.center_cycle (hl : Least W T) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    ∃ Z, Cycle c Z T ∧ Translate W Z := by
  obtain ⟨a,he⟩ := hc.axis hc.rank_bounds hw ⟨hl.1,hl.2.1⟩
  let Y := Tangential.shift W a
  have hy := hw.shift a
  have hk := hl.shift a
  have ht := half_pos hl.1
  have hne : c.signal Y 0 ≠ c.signal Y (T/2) := fun hh =>
    ht.ne (hk.signal_inj hc hy he ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ hh)
  rcases hne.lt_or_gt with h|h
  · refine ⟨Tangential.shift Y (T/2),⟨hy.shift _,hk.shift _,he.shift_half hk.2.1,?_⟩,
      Translate.of_shifts (x:=T/2+a) (y:=0) (by rw [shift_zero,shift_add])⟩
    have hp := hk.2.1.signal hc 0
    rw [zero_add] at hp
    rw [hc.signal_shift Y (T/2) (T/2),hc.signal_shift Y (T/2) 0,add_halves,zero_add]
    exact hp.trans_lt h
  exact ⟨Y,⟨hy,hk,he,h⟩,Translate.of_shifts (x:=a) (y:=0) (by rw [shift_zero])⟩

theorem Cells.Lines.reduce_to_cycles (hc : c.Lines) (hq : c.PulseStatement) (U : Field) :
    Matched U ↔ U = liftLine c.upper ∨ U = liftLine c.lower ∨
      Translate (liftLine c.upper-U) c.Q ∨
      ∃ Z T, Cycle c Z T ∧ Translate (liftLine c.upper-U) Z := by
  let w := liftLine c.upper - U
  have h0 : c.U w = U := sub_sub_cancel _ _
  have he : Matched U ↔ w = 0 ∨ PositiveCell c.upper w := by
    rw [← hc.matched_iff,h0]
  rw [he]
  constructor
  · rintro (hz|hw)
    · exact Or.inl (sub_eq_zero.mp hz).symm
    right
    rcases hc.orbit_alternatives hw with hh|hp|⟨T,ht,_⟩
    · exact Or.inl (by rw [← h0,hh,c.U_w₀])
    · exact Or.inr (Or.inl ((hq.2.2.2.2.2 w hp).1))
    obtain ⟨Z,hz,htr⟩ := ht.center_cycle hc hw
    exact Or.inr (Or.inr ⟨Z,T,hz,htr⟩)
  rintro (rfl|rfl|⟨a,ha⟩|⟨Z,T,hz,a,ha⟩)
  · exact Or.inl (sub_self _)
  · exact Or.inr hc.positive_line
  · have hp := ((hq.2.1 _).mpr rfl).1
    right
    unfold w
    rw [ha]
    exact hp.1.shift _
  · right
    unfold w
    rw [ha]
    exact hz.cell.shift _

end Tangential
