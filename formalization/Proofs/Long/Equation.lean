module
public import Proofs.Long.Tail

/-! The chord equation covers both a difference of two profiles
and a Jacobi field at one profile. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {W Y D : Field} {T t : ℝ}

def window (T : ℝ) := {p : Pt | |p.2| ≤ T/2}

def chord (c : Cells) (W Y : Field) : Field :=
  fun p => 2*c.upper p.1-W p-Y p

structure ChordField (c : Cells) (T : ℝ) (W Y D : Field) : Prop where
  left : WaveEnd c T W
  right : WaveEnd c T Y
  even : EvenZ D
  reg : ContDiff ℝ 2 D
  eq : ∀ p, lap D p = chord c W Y p * D p

lemma WaveEnd.chord_field (h : WaveEnd c T W) (k : WaveEnd c T Y) (hq : c.PulseStatement) :
    ChordField c T W Y (W-Y) := by
  have hw := h.cell hq
  have hy := k.cell hq
  refine ⟨h,k,fun s z => by simp only [Pi.sub_apply,h.even hq _ _,k.even hq _ _],
    hw.1.1.sub hy.1.1,fun p => ?_⟩
  rw [lap_sub hw.1.1.contDiffAt hy.1.1.contDiffAt,Pi.sub_apply,chord]
  linear_combination hy.1.2 p - hw.1.2 p

lemma Wave.jacobi_chord (h : Wave c.upper W T) (he : EvenZ D)
    (hd : SlowJacobi (c.U W) D) : ChordField c T W W D := by
  refine ⟨.inl h,.inl h,he,hd.reg,fun p => ?_⟩
  have hh := hd.eq p
  simp only [chord,Cells.U,Pi.sub_apply,liftLine] at hh ⊢
  linear_combination -hh

lemma ChordField.smul (h : ChordField c T W Y D) (t : ℝ) : ChordField c T W Y (t • D) := by
  refine ⟨h.left,h.right,fun s z => by simp only [Pi.smul_apply,h.even s z],
    h.reg.const_smul t,fun p => ?_⟩
  rw [lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h.eq]
  ring

lemma ChordField.neg (h : ChordField c T W Y D) : ChordField c T W Y (-D) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma square_abs {p q : Pt} {r : ℝ} (h : q ∈ square p r) :
    |q.1| ≤ |p.1|+r ∧ |q.2| ≤ |p.2|+r := by
  constructor
  · exact le_trans (by simpa only [add_sub_cancel,add_sub_cancel_right] using
      (abs_add_le p.1 (q.1-p.1))) (add_le_add le_rfl h.1)
  · exact le_trans (by simpa only [add_sub_cancel,add_sub_cancel_right] using
      (abs_add_le p.2 (q.2-p.2))) (add_le_add le_rfl h.2)

lemma ChordField.local_gradient (hc : c.Lines) (hq : c.PulseStatement) (p : Pt) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T W Y D}, ChordField c T W Y D →
      Uniform (window T) D 1 → |p.2| + 2 ≤ T/2 →
      ∀ x ∈ square p 1, |dx D x| ≤ A ∧ |dy D x| ≤ A := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,hC⟩ := hc.1.2.2
  let K := 2*(|p.1|+2+|C|)+B+B
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*1+K+1,by positivity,fun {T W Y D} h hu ht x hx => ?_⟩
  have hm (y : Pt) (hy : y ∈ square x 1) : |D y| ≤ 1 := by
    apply hu y
    change |y.2| ≤ T/2
    linarith only [ht,(square_abs hx).2,(square_abs hy).2]
  have hl : Uniform (square x 1) (lap D) K := by
    intro y hy
    rw [h.eq,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hm y hy)).trans
    have h1 := ((h.left.cell hq).2.1.le_sup y).trans (hb W (h.left.cell hq))
    have h2 := ((h.right.cell hq).2.1.le_sup y).trans (hb Y (h.right.cell hq))
    apply (abs_sub ..).trans
    apply add_le_add _ h2
    apply (abs_sub ..).trans
    apply add_le_add _ h1
    rw [abs_mul,abs_of_pos (hc.isUpper.pos _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [(abs_le.mp (hC y.1)).2,le_abs_self C,(square_abs hx).1,(square_abs hy).1]
  exact ⟨local_dx_bound h.reg zero_le_one hk hm hl,local_dy_bound h.reg zero_le_one hk hm hl⟩

end Tangential
