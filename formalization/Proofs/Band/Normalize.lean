module
public import Proofs.Band.Maximum

/-! Normalization by the value of the translation mode at a fixed
point, uniformly in the multiplier for all sufficiently small levels. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist
open scoped Topology ContDiff
variable {c : Cells} {T ε B β a : ℝ} {W : Field} {u v : CField} {F : ℝ → Field} {P : Line}

def gap (β : ℝ) := 1 - multiplier β

lemma gap_nonzero (hb : ¬IntegerTwist β) : gap β ≠ 0 :=
  sub_ne_zero.mpr fun e => hb (integer_iff.mpr e.symm)

lemma gap_le (β : ℝ) : ‖gap β‖ ≤ 2 :=
  (norm_sub_le ..).trans_eq (by rw [norm_one,unit_mul]; norm_num)

lemma end_eq (h : Twisted T β v) (s : ℝ) :
    v (s,T/2) = multiplier β * v (s,-(T/2)) := by
  simpa only [show -(T/2)+T=T/2 by ring] using h s (-(T/2))

lemma real_eq (h : TwistEquation T β (c.U W) a v) (z : ℂ) (p : Pt) :
    err c W (Complex.re ∘ (z • v)) p = -a*(z*v p).re := by
  rw [err,Pi.sub_apply,(equation_iff.mp (h.smul z)).2.2.2.1]
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

lemma mode_peak (hc : c.Lines) (hw : Wave c.upper W T) (h : TwistMode T β (c.U W) a v) :
    ∃ p ∈ window T, v p ≠ 0 ∧ size T v ‖v p‖ := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp h.2
  obtain ⟨x,hx,he⟩ := (twisted_modulus h.1.2.1).on_window hw.2.1 p
  exact peak (rapid_mode hc hw h.1) x hx (norm_pos_iff.mp (he ▸ norm_pos_iff.mpr hp))

lemma source_bound (h : TwistEquation T β (c.U W) a v) (hu : size T v B)
    (z : ℂ) : Uniform (window T) (err c W (Complex.re ∘ (z • v))) (‖z‖*(|a| * B)) := by
  intro p hp
  rw [real_eq h,abs_mul,abs_neg,mul_left_comm ‖z‖]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu p hp) (norm_nonneg _)

lemma pin_ne (hc : c.Lines) (hw : Wave c.upper W T) (h : TwistMode T β (c.U W) a v)
    (hε : Control c T ε) (ha : |a| < ε) : v pin ≠ 0 := by
  intro hn
  obtain ⟨p,hp,hp',hu⟩ := mode_peak hc hw h
  have hh : Pinned c T (|a| * ‖v p‖) W (multiplier β) v :=
    ⟨hw,unit_mul _,rapid_mode hc hw h.1,hn,end_eq h.1.2.1,fun s => by
      rw [end_eq h.1.2.2.1,sub_self,norm_zero]; positivity,source_bound h.1 hu⟩
  exact (mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hp')).not_ge (hh.bound hε p hp)

structure Mode (c : Cells) (T β a : ℝ) (W : Field) (v : CField) : Prop where
  wave : Wave c.upper W T
  eq : TwistEquation T β (c.U W) a v
  value : v pin = ↑(dy W pin)

lemma normalized (h : ValleyPath c F P) (hq : c.PulseStatement) :
    ∀ᶠ T in atTop, ∀ W, Wave c.upper W T → ∀ β : ℝ,
      ∃ v, Mode c T β (twistLevel T β (c.U W) 2) W v := by
  obtain ⟨ε,he,hc⟩ := control h.lines hq
  filter_upwards [hc,second_small h (half_pos he)] with T ht hn W hw β
  obtain ⟨v,hv⟩ := (spectrum h.lines hw.1 hw.2.1 hw.2.2.1 β).2.2.1 2 (by decide)
  have hp := pin_ne h.lines hw hv ht ((hn W hw β).trans_lt (half_lt_self he))
  exact ⟨_,hw,hv.1.smul (↑(dy W pin)/v pin),div_mul_cancel₀ _ hp⟩

end Tangential.Band
