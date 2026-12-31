module
public import Proofs.CrestBox.Bounds

/-! Infeasible boxes and the two upper bounds on the product of curvature and its rate. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest
namespace Inside
variable {p : Point} {q : Box} (h : Inside p q)
include h

lemma hiC : 0 < r q.C := h.cpos.trans_le h.curvature
lemma bpos : 0 < p.b := h.apos.trans_le h.ab
lemma aB : q.a ≤ q.B := le.mp (h.aLo.trans (h.ab.trans h.bound_b))

lemma sum_high : p.f+p.x*p.a*p.l ≤ r q.hi + r q.A + r q.C := by
  linarith only [h.ode,h.high_potential,h.au,h.curvature]

lemma square_high : p.x*p.a^2 ≤ r (up q.X (up q.A q.A)) := by
  rw [sq]
  exact (mul_le_mul h.xu ((mul_le_mul h.au h.au h.apos.le (nonneg _)).trans (up_ge ..))
    (mul_nonneg h.apos.le h.apos.le) (nonneg _)).trans (up_ge ..)

lemma square_low : r (down q.x (down q.a q.a)) ≤ p.x*p.a*p.l := by
  rw [mul_assoc]
  exact (down_le ..).trans (mul_le_mul h.xl ((down_le ..).trans
    (mul_le_mul h.aLo (h.aLo.trans h.al) (nonneg _) h.apos.le)) (nonneg _) h.xpos)

lemma not_discard : q.discard ≠ true := by
  simp only [ne_eq,Box.discard,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq]
  rintro (((hb|hb)|hb)|hb)
  · have hh := le.mpr hb
    rw [add,times,times,times] at hh
    norm_num at hh
    linarith only [h.energy,h.square_high,hh,h.fu,h.low_potential]
  · exact h.hiC.ne' (by rw [hb,zero])
  · have hh := lt.mpr hb
    rw [add,add,add] at hh
    linarith only [h.sum_high,h.fl,h.square_low,hh]
  exact hb.not_ge h.aB

lemma Y₀ : p.b*p.c ≤ r q.Y₀ := by
  rw [Box.Y₀,minimum]
  exact le_min ((mul_le_mul h.bound_b h.curvature h.cpos.le (nonneg _)).trans (up_ge ..))
    (h.bc.trans ((mul_le_mul h.au h.bound_l (h.apos.le.trans h.al) (nonneg _)).trans (up_ge ..)))

lemma Y : p.b*p.c ≤ r q.Y := by
  rw [Box.Y]
  split
  · exact h.Y₀
  next hx =>
    rw [minimum]
    have hp := pos (Nat.pos_of_ne_zero hx)
    refine le_min h.Y₀ (le_trans ?_ (over_ge _ _ hp))
    rw [le_div_iff₀ hp,trunc,add,add]
    apply le_max_of_le_right
    have hb := mul_le_mul h.xl h.bc (mul_nonneg h.bpos.le h.cpos.le) h.xpos
    linarith only [h.sum_high,h.fl,hb]

end Inside
end Tangential.CrestBox
