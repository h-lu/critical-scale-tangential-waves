module
public import Proofs.Orbits.Periods

/-! Canonical centering by the Gaussian signal. A cycle is initially
defined without requiring pointwise monotonicity of the field. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
variable {c : Cells} {W Z : Field} {T L a b : ℝ}

structure Cycle (c : Cells) (W : Field) (T : ℝ) : Prop where
  cell : PositiveCell c.upper W
  least : Least W T
  even : EvenZ W
  order : c.signal W (T/2) < c.signal W 0

lemma EvenZ.signal (he : EvenZ W) (hc : c.Lines) (z : ℝ) :
    c.signal W (-z) = c.signal W z := by
  rw [hc.signal_eq,hc.signal_eq]
  exact integral_congr_ae (Eventually.of_forall fun s => congrArg (c.weight s * ·) (he _ _))

lemma EvenZ.stationary (he : EvenZ W) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    deriv (c.signal W) 0 = 0 := by
  have h := neg_deriv_even (hc.signal_diff hw) (he.signal hc) 0
  rw [neg_zero] at h
  linarith

lemma Cells.Lines.same_even (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hz : PositiveCell c.upper Z) (he : EvenZ W) (he' : EvenZ Z)
    (hs : c.signal W 0 = c.signal Z 0) : W = Z :=
  hc.signal_unique hw hz hs ((he.stationary hc hw).trans (he'.stationary hc hz).symm)

lemma Cells.Lines.signal_lt (hc : c.Lines) (hw : PositiveCell c.upper W)
    (ha : ∀ s, W (s,a) < W (s,b)) : c.signal W a < c.signal W b := by
  rw [hc.signal_eq,hc.signal_eq,← sub_pos,← integral_sub
    (signal_int c hw.1.1.continuous hw.2.1 _) (signal_int c hw.1.1.continuous hw.2.1 _)]
  have hp (s : ℝ) := sub_pos.mpr (mul_lt_mul_of_pos_left (ha (s/Real.sqrt c.v₀)) (hc.weight_pos s))
  refine integral_pos_of_integrable_nonneg_ne_zero
    ((c.weight_cont.mul (row_cont c hw.1.1.continuous b)).sub
      (c.weight_cont.mul (row_cont c hw.1.1.continuous a)))
    ((signal_int c hw.1.1.continuous hw.2.1 b).sub (signal_int c hw.1.1.continuous hw.2.1 a))
    (fun s => (hp s).le) (x:=0) (hp 0).ne'

lemma Wave.cycle (h : Wave c.upper W T) (hc : c.Lines) : Cycle c W T :=
  ⟨h.1,h.least,h.2.2.2.1,hc.signal_lt h.1 (fun s =>
    h.peak s (T/2) ⟨half_pos h.2.1,half_lt_self h.2.1⟩)⟩

lemma Least.signal_noncritical (hl : Least W T) (hc : c.Lines) (hw : PositiveCell c.upper W)
    (he : EvenZ W) (ha : a ∈ Ioo 0 (T/2)) : deriv (c.signal W) a ≠ 0 := by
  intro hz
  have hp := axes_period (show EvenZ (Tangential.shift W 0) by rwa [shift_zero]) (hc.signal_axis hw hz)
  have hh := hl.2.2 _ (by linarith only [ha.1]) hp
  linarith only [hh,ha.2]

lemma Least.signal_inj (hl : Least W T) (hc : c.Lines) (hw : PositiveCell c.upper W)
    (he : EvenZ W) : InjOn (c.signal W) (Icc 0 (T/2)) := by
  have hne (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ T/2) (hxy : x < y)
      (heq : c.signal W x = c.signal W y) : False := by
    obtain ⟨z,hz,h0⟩ := exists_deriv_eq_zero hxy (hc.signal_diff hw).continuous.continuousOn heq
    exact hl.signal_noncritical hc hw he ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩ h0
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hl|hl|hl
  · exact (hne x y hx.1 hy.2 hl hxy).elim
  · exact hl
  exact (hne y x hy.1 hx.2 hl hxy.symm).elim

lemma Cycle.strict (h : Cycle c W T) (hc : c.Lines) :
    StrictAntiOn (c.signal W) (Icc 0 (T/2)) :=
  (hc.signal_diff h.cell).continuous.continuousOn.strictAntiOn_of_injOn_Icc
    (half_pos h.least.1).le h.order.le (h.least.signal_inj hc h.cell h.even)

lemma Cycle.peak_unique (h : Cycle c W T) (hc : c.Lines) (k : Cycle c Z L)
    (hs : c.signal W 0 = c.signal Z 0) : W = Z ∧ T = L := by
  have he := hc.same_even h.cell k.cell h.even k.even hs
  subst Z
  exact ⟨rfl,h.least.unique k.least⟩

lemma Cycle.trough_unique (h : Cycle c W T) (hc : c.Lines) (k : Cycle c Z L)
    (hs : c.signal W (T/2) = c.signal Z (L/2)) : W = Z ∧ T = L := by
  have he : shift W (T/2) = shift Z (L/2) :=
    hc.same_even (h.cell.shift _) (k.cell.shift _) (h.even.shift_half h.least.2.1)
      (k.even.shift_half k.least.2.1) (by rwa [hc.signal_shift,hc.signal_shift,zero_add,zero_add])
  have hp := h.least.shift (T/2)
  rw [he] at hp
  have hT := hp.unique (k.least.shift _)
  subst L
  exact ⟨by simpa only [← shift_add,neg_add_cancel,shift_zero] using
    congrArg (fun F => shift F (-(T/2))) he,rfl⟩

end Tangential
