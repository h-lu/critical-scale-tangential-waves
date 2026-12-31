module
public import Proofs.Ends.WeakInverse

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Galerkin Nodal
variable {c : Cells} {T l : ℝ} {W : Field}

structure Facts (c : Cells) (W : Field) (T : ℝ) : Prop where
  lines : c.Lines
  wave : Wave c.upper W T
  var : Variational c.upper T W
  kernel : ∀ f, CellKernel (some T) (c.U W) f ↔ ∃ a : ℝ, f = a • dy W

lemma facts (hc : c.Planar) (hw : Wave c.upper W T) : Facts c W T := by
  have h := hc.2.2.2.2.1.2.1
  obtain ⟨ht,he⟩ := h _ _ hw
  obtain ⟨V,hv,hw'⟩ := hc.1.variational_wave hc.1.rank_bounds ht
  rw [show V = W from (h _ _ hw').2.trans he.symm] at hv
  have hi : (↑(1:ℕ) : ℝ) < T / c.LStar := by
    rw [Nat.cast_one,lt_div_iff₀ hc.1.LStar_pos,one_mul]; exact ht
  have hd : Translate W (c.W (T / (↑(1:ℕ) : ℝ))) :=
    ⟨0,by simp [he]⟩
  have hk := (hc.2.2.2.2.2.2.1 T hw.2.1).2 1 le_rfl hi W hd
  exact ⟨hc.1,hw,hv,hk.2.2.2⟩

namespace Facts
variable (h : Facts c W T)
include h

lemma mode : StrongMode (some T) (c.U W) 0 (dy W) :=
  h.wave.1.dy_mode h.lines.isUpper h.var.allowed (show FiniteEnds (some T) W from h.wave.2.1)
lemma matched : Matched (c.U W) := (h.lines.matched_iff _).mpr (.inr h.wave.1)
lemma per : Period (c.U W) T := by
  change shift (liftLine c.upper) T - shift W T = _
  rw [show shift (liftLine c.upper) T = liftLine c.upper from rfl,h.wave.2.2.1]; rfl
lemma sym : EvenZ (c.U W) := by
  intro x y
  simp only [Cells.U,Pi.sub_apply,liftLine,h.wave.2.2.2.1 x y]
lemma odd : ∀ s z, dy W (s,-z) = -dy W (s,z) :=
  h.wave.2.2.2.1.odd (h.wave.1.1.1.differentiable (by decide))

lemma crest : ∀ s, dy W (s,0) = 0 := by
  intro s
  have he := h.odd s 0
  rw [neg_zero] at he
  linarith
lemma trough : ∀ s, dy W (s,T/2) = 0 := by
  intro s
  have he := congrFun h.mode.allowed.2 (s,-(T/2))
  simp only [shift,show -(T/2)+T = T/2 by ring,h.odd] at he
  linarith

end Facts

def restricted (W : Field) (T : ℝ) := part (sector T (dy W) (-1)) (dy W)

namespace Facts
variable (h : Facts c W T)
include h

lemma side : Side (sector T (dy W) (-1)) (dy W) :=
  side_sector h.wave.2.1 h.mode.allowed.2 (h.mode.smooth.of_le (by decide)) h.odd
    (neg_ne_zero.mpr one_ne_zero)

lemma form : CellForm (some T) (restricted W T) :=
  h.side.form (repeats_sector h.wave.2.1 h.mode.allowed.2 _) h.mode.form

lemma qzero : cellQ (some T) (c.U W) (restricted W T) = 0 := part_zero h.mode h.form

lemma sector_in {p : Pt} (hp : p ∈ slab (T/2)) : p ∈ sector T (dy W) (-1) :=
  ⟨gate_pos h.wave.2.1 hp,by simpa using h.wave.2.2.2.2 p.1 p.2 hp⟩

lemma pairing : pair (some T) (restricted W T).1 (W*W) ≠ 0 := by
  intro hn
  have ht := h.wave.2.1
  have hk := h.var.equality h.lines h.form h.side.continuous h.qzero hn
  have hg : gate T (-(T/4)) < 0 := by
    rw [gate,mul_neg,neg_div,Real.sin_neg,neg_lt_zero]
    exact gate_pos ht (z := T/4) ⟨by positivity,by linarith⟩
  have hz : (restricted W T).1 = 0 := by
    apply h.lines.kernel_zero h.lines.rank_bounds h.wave.1 hk (a := -(T/4))
    filter_upwards [(gate_cont T).continuousAt.eventually (gt_mem_nhds hg)] with z hz
    exact fun s => indicator_of_notMem (show (s,z) ∉ sector T (dy W) (-1) from fun k =>
      hz.not_ge k.1.le) _
  have hp := h.sector_in (p:=(0,T/4)) ⟨by dsimp; positivity,by dsimp; linarith⟩
  exact h.side.interior _ hp ((indicator_of_mem hp _).symm.trans (congrFun hz _))
end Facts

end Tangential.Ends
