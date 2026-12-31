module
public import Proofs.Nodal.Axis

/-! Existence at each prescribed least period above the line resonance,
with strict half-period monotonicity and index one. -/
public noncomputable section
namespace Tangential
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {W : Field} {T : ℝ}

lemma Cells.Lines.strict_half (hc : c.Lines) (hr : c.RankBounds)
    (hw : PositiveCell c.upper W) (ha : Allowed (some T) W) (hv : Varies W)
    (hd : ∀ s z, z ∈ Ioo 0 (T/2) → dy W (s,z) ≤ 0) :
    ∀ s z, z ∈ Ioo 0 (T/2) → dy W (s,z) < 0 := by
  let S : Set Pt := univ ×ˢ Ioo 0 (T/2)
  have ho : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hl : IsPreconnected S := isPreconnected_univ.prod isPreconnected_Ioo
  have hm := hw.dy_mode hc.isUpper ha (show FiniteEnds (some T) W from ha.1)
  have hu : Matched (c.U W) := (hc.matched_iff W).mpr (.inr hw)
  have he (x : Pt) (_ : x ∈ S) : lap (-dy W) x ≤ 2*c.U W x*(-dy W) x := by
    rw [lap_neg,Pi.neg_apply,Pi.neg_apply,hw.lap_dy_eq hc.isUpper]
    simp only [Cells.U,Pi.sub_apply,liftLine]
    exact le_of_eq (by ring)
  have hh := strong_on hm.smooth.neg (continuous_const.mul hu.1.continuous) ho hl
    (fun x hx => neg_nonneg.mpr (hd _ _ hx.2)) he
  rcases hh with hh|hh
  · apply False.elim
    apply hv.dy_ne (hw.1.1.differentiable (by decide))
    apply hc.kernel_zero hr hw (hw.dy_kernel hc.isUpper ha (show FiniteEnds (some T) W from ha.1))
      (a := T/4)
    have ht := ha.1
    filter_upwards [isOpen_Ioo.mem_nhds (show T/4 ∈ Ioo 0 (T/2) from
      ⟨by positivity,by linarith⟩)] with z hz
    exact fun s => neg_eq_zero.mp (hh (s,z) ⟨trivial,hz⟩)
  exact fun s z hz => neg_pos.mp (hh (s,z) ⟨trivial,hz⟩)

lemma Variational.wave (h : Variational c.upper T W) (hc : c.Lines) (hr : c.RankBounds)
    (hv : Varies W) (he : EvenZ W) :
    Wave c.upper W T ∨ Wave c.upper (shift W (T/2)) T := by
  obtain ⟨ht,hp⟩ := h.allowed
  rcases Nodal.polarity hc hr h he with hn|hn
  · exact Or.inl ⟨h.cell,ht,hp,he,hc.strict_half hr h.cell h.allowed hv hn⟩
  have ha : Allowed (some T) (shift W (T/2)) := ⟨ht,hp.shift _⟩
  have hw := h.cell.shift (T/2)
  have hd := h.cell.1.1.differentiable (by decide)
  refine Or.inr ⟨hw,ht,ha.2,he.shift_half hp,hc.strict_half hr hw ha (hv.rotate _) ?_⟩
  intro s z hz
  rw [dy_shift hd]
  have hh := congrFun (hp.dy hd) (s,-(T/2-z))
  simp only [shift,show -(T/2-z)+T = z+T/2 by ring,he.odd hd] at hh
  exact hh.le.trans (neg_nonpos.mpr (hn _ _ ⟨by linarith [hz.2],by linarith [hz.1]⟩))

lemma Variational.index (h : Variational c.upper T W) (hc : c.Lines) :
    Count ℝ (Negative (some T) (c.U W)) 1 := by
  refine index_one_of_orthogonal hc h.cell h.allowed (h.norms hc).2 (fun v hv ho => ?_)
  have he := h.second _ hv
  rw [ho,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  exact nonneg_of_mul_nonneg_right he h.pos

theorem Cells.Lines.variational_wave (hc : c.Lines) (hr : c.RankBounds) (ht : c.LStar < T) :
    ∃ W, Variational c.upper T W ∧ Wave c.upper W T := by
  obtain ⟨f,hf,hv,_⟩ := hc.variational ht
  obtain ⟨a,he⟩ := hc.axis hr hf.cell hf.allowed
  have hh := hf.rotate hc a
  rcases hh.wave hc hr (hv.rotate a) he with h|h
  · exact ⟨_,hh,h⟩
  exact ⟨_,hh.rotate hc _,h⟩

theorem Cells.Lines.wave_exists (hc : c.Lines) (hr : c.RankBounds) (ht : c.LStar < T) :
    ∃ W, Wave c.upper W T ∧ Centered W ∧ Least W T ∧
      (∀ a b, shift W a = shift W b ↔ SameAngle T a b) ∧
      ∀ a, Count ℝ (Negative (some T) (c.U (shift W a))) 1 := by
  obtain ⟨W,hw,h⟩ := hc.variational_wave hr ht
  exact ⟨W,h,h.centered hc.isUpper,h.least,h.least.shift_iff,fun a => (hw.rotate hc a).index hc⟩

end Tangential

