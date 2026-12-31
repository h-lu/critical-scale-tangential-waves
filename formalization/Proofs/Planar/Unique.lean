module
public import Proofs.PeriodFull
public import Proofs.StressFull
public import Proofs.Fourier.Lines

/-! The strict period law determines the centered representative
and identifies all periodic translates, including on the plane. -/
public noncomputable section
namespace Tangential
open Set Filter
variable {c : Cells} {F : ℝ → Field} {P : Line} {H T : ℝ} {W Z : Field} {V : Line}

lemma Wave.center_of_translate (hz : Wave V Z T) (hw : Centered W) (ht : Translate W Z) :
    W = Z := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨s,hs⟩ := hw
  have hp : Function.Periodic (shift Z) T := fun t => by rw [shift_add,hz.2.2.1]
  obtain ⟨z,hz',he⟩ := hp.exists_mem_Ico hz.2.1 a 0
  rw [zero_add] at hz'
  rw [he] at hs ⊢
  rcases hz'.1.eq_or_lt with hx|hx
  · rw [← hx,shift_zero]
  have hu := hs (s,-z)
  simp only [shift,neg_add_cancel,zero_add] at hu
  exact absurd hu (hz.peak s z ⟨hx,hz'.2⟩).not_ge

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma period_anti : StrictAntiOn (c.lengthH F P) (Ioo 0 c.HStar) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..) h.length_analytic.continuousOn
  rw [interior_Ioo]
  exact h.period_law

lemma period_gt (hi : H ∈ Ioo 0 c.HStar) : c.LStar < c.lengthH F P H := by
  obtain ⟨x,hx,hx'⟩ := exists_between hi.2
  have hj : x ∈ Ioo 0 c.HStar := ⟨hi.1.trans hx,hx'⟩
  refine lt_of_le_of_lt (le_of_tendsto h.length_line ?_) (h.period_anti hi hj hx)
  filter_upwards [Ioo_mem_nhdsLT hx'] with y hy
  exact (h.period_anti hj ⟨hj.1.trans hy.1,hy.2⟩ hy.1).le

lemma period_bij : BijOn (c.lengthH F P) (Ioo 0 c.HStar) (Ioi c.LStar) := by
  refine ⟨fun _ hu => h.period_gt hu,h.period_anti.injOn,fun T ht => ?_⟩
  obtain ⟨W,hw⟩ := h.lines.above_star T ht
  have hh := h.all_waves hw
  exact ⟨_,hh.1,hh.2.2.symm⟩

lemma wave_gt (hw : Wave c.upper W T) : c.LStar < T := by
  obtain ⟨hi,_,ht⟩ := h.all_waves hw
  rw [ht]
  exact h.period_gt hi

lemma wave_unique (hw : Wave c.upper W T) (hz : Wave c.upper Z T) : W = Z := by
  obtain ⟨hi,he,ht⟩ := h.all_waves hw
  obtain ⟨hj,he',ht'⟩ := h.all_waves hz
  exact he.trans ((congrArg _ (h.period_anti.injOn hi hj (ht.symm.trans ht'))).trans he'.symm)

theorem wave_statement (hf : ∀ L, c.LStar < L → Wave c.upper (c.W L) L) : c.WaveStatement := by
  have all (W L) (hw : Wave c.upper W L) : c.LStar < L ∧ W = c.W L :=
    ⟨h.wave_gt hw,h.wave_unique hw (hf L (h.wave_gt hw))⟩
  have tr (W L) (hw : PositiveCell c.upper W) (hl : Least W L) :
      c.LStar < L ∧ Translate W (c.W L) := by
    obtain ⟨Z,hz,ht⟩ := hl.center_cycle h.lines hw
    obtain ⟨hu,he⟩ := all _ _ (hz.wave h.lines)
    exact ⟨hu,he ▸ ht⟩
  refine ⟨fun L ht => ?_,all,fun W L hw hl =>
    ⟨(tr _ _ hw hl).1,(tr _ _ hw hl).2,hw.infinite h.lines.isUpper hl.1 hl.2.1,
      hl.not_memLp hw.1.1⟩⟩
  have hw := hf L ht
  exact ⟨hw,hw.centered h.lines.isUpper,hw.least,fun W hp hc hl =>
    hw.center_of_translate hc (tr _ _ hp hl).2,hw.least.shift_iff⟩

end ValleyPath

lemma Cells.Lines.exhaustion (hc : c.Lines) (hq : c.PulseStatement) (hw : c.WaveStatement) :
    c.Exhaustion := by
  intro U
  rw [hc.reduce_to_cycles hq]
  refine or_congr_right (or_congr_right (or_congr_right ⟨?_,?_⟩))
  · rintro ⟨Z,T,hz,ht⟩
    obtain ⟨hi,he⟩ := hw.2.1 _ _ (hz.wave hc)
    exact ⟨T,hi,he ▸ ht⟩
  rintro ⟨L,hl,ht⟩
  exact ⟨_,L,((hw.1 _ hl).1.cycle hc),ht⟩

end Tangential
