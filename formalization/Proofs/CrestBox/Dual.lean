module
public import Proofs.CrestBox.Compare

/-! A single nonnegative linear combination certifies the second inequality, even when the lower estimate for J is negative. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest

lemma cast_three {a b c d e g h i j k : ℕ} (he : a*b*c + d*e*g + h*i*S < j*k*S) :
    r a*r b*r c + r d*r e*r g + r h*r i < r j*r k := by
  apply lt_of_mul_lt_mul_right _ (pow_nonneg S_pos.le 3)
  unfold r
  have := S_pos
  have hh : (a:ℝ)*b*c + (d:ℝ)*e*g + (h:ℝ)*i*S < (j:ℝ)*k*S := by exact_mod_cast he
  field_simp
  linarith only [hh]

lemma Box.m_le (q : Box) : q.m ≤ 2*q.C := min_le_left ..

namespace Inside
variable {p : Point} {q : Box} (h : Inside p q)
include h

lemma m_bound : r q.m - r q.neg ≤ p.J := by
  apply le_trans _ h.J
  rw [Box.m,Box.neg,minimum,trunc,trunc]
  rcases le_total (r q.J₁) (r q.J₂) with ha|ha
  · rw [max_eq_left (sub_nonpos.mpr ha),max_eq_right (sub_nonneg.mpr ha)]
    linarith only [min_le_right (r (2*q.C)) (0:ℝ)]
  rw [max_eq_right (sub_nonneg.mpr ha),max_eq_left (sub_nonpos.mpr ha),sub_zero]
  exact min_le_right ..

lemma dual (ht : q.second = true) :
    r q.neg*(r q.B-r q.a)*r q.C + r q.m*r q.C*r q.A + (2*r q.C-r q.m)*r q.Y <
      r q.L*r q.C := by
  rw [Box.second,Nat.blt_eq] at ht
  have he := cast_three ht
  rw [sub h.aB,sub q.m_le,times,Nat.cast_ofNat] at he
  exact he

set_option maxHeartbeats 400000 in
lemma second (ht : q.second = true) : 0 < p.D := by
  have hm : 0 ≤ 2*r q.C-r q.m := by
    have hh := le.mpr q.m_le
    rw [times,Nat.cast_ofNat] at hh
    exact sub_nonneg.mpr hh
  have h₀ := mul_le_mul_of_nonneg_right h.L (nonneg q.C)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.m_bound
    (sub_nonneg.mpr h.ab)) (nonneg q.C)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub h.bound_b h.aLo)
    (mul_nonneg (nonneg q.neg) (nonneg q.C))
  have h₃ := mul_le_mul_of_nonneg_left h.au (mul_nonneg (nonneg q.m) (nonneg q.C))
  have h₄ := mul_le_mul_of_nonneg_left h.Y hm
  have h₅ := mul_le_mul_of_nonneg_left h.curvature (mul_nonneg (nonneg q.m) h.bpos.le)
  unfold Point.D
  apply pos_of_mul_pos_right _ (nonneg q.C)
  linarith only [h.dual ht,h₀,h₁,h₂,h₃,h₄,h₅]

theorem signs (ht : q.good = true) : p.R < 0 ∧ 0 < p.D := by
  rw [Box.good,Bool.or_eq_true,Bool.and_eq_true] at ht
  obtain ⟨hr,hd⟩ := ht.resolve_left h.not_discard
  exact ⟨h.first hr,h.second hd⟩

end Inside
end Tangential.CrestBox
