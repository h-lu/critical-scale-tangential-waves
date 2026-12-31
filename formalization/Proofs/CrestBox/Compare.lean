module
public import Proofs.CrestBox.Discard

/-! Directed estimates for the two differentiation formulas. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest
namespace Inside
variable {p : Point} {q : Box} (h : Inside p q)
include h

lemma divide {n : ℕ} {x : ℝ} (he : r n ≤ x) :
    r (quo n (4*q.F)) ≤ x/(4*p.f) := by
  have hu : r (4*q.F) = 4*r q.F := by rw [times]; norm_num
  have hf := h.hiF
  refine (quo_le _ _ (by rw [hu]; positivity)).trans ?_
  rw [hu]
  exact div_le_div₀ (le_trans (nonneg _) he) he (mul_pos (by norm_num) h.fpos)
    (mul_le_mul_of_nonneg_left h.fu (by norm_num))

lemma P : p.P ≤ r q.P := by
  have he := h.divide (n:=S) one.le
  have ha := (down_le ..).trans (mul_le_mul h.xl h.aLo (nonneg _) h.xpos)
  rw [Box.P,trunc,add,show r (3*S/4) = 3/4 by norm_num [r,S]]
  unfold Point.P
  exact le_max_of_le_right (by linarith only [he,ha])

lemma first (hh : q.first = true) : p.R < 0 := by
  simp only [Box.first,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at hh
  rcases hh with he|he
  · exact h.toValid.negative (h.P.trans_eq (by rw [he,zero]))
  have hb := lt.mpr he
  rw [times,add,add,times,times] at hb
  norm_num at hb
  have hp := (mul_le_mul_of_nonneg_left h.P h.bpos.le).trans
    ((mul_le_mul_of_nonneg_right h.bound_b (nonneg _)).trans (up_ge ..))
  unfold Point.R
  linarith only [hp,hb,h.ca,h.high_potential,h.fl,h.aLo]

lemma J : r q.J₁ - r q.J₂ ≤ p.J := by
  have hv := h.divide h.low_potential
  have hu := (down_le ..).trans (mul_le_mul h.xl h.low_slope (nonneg _) h.xpos)
  have hf := ceil (5*q.F) 4 (by decide)
  rw [times] at hf
  rw [Box.J₁,Box.J₂,add,add,add (_/4+1),times,show r (S/2) = 1/2 by norm_num [r,S]]
  norm_num at hf ⊢
  unfold Point.J
  linarith only [h.low_potential,hv,hu,hf,h.fu]

lemma term : r (down ((20*S-q.X)/5) q.u) ≤ 3*p.u+p.w := by
  have h₀ := floor (20*S-q.X) 5 (by decide)
  rw [sub (h.ten.trans (by decide : 10*S ≤ 20*S)),times,one] at h₀
  norm_num at h₀
  have hh : r ((20*S-q.X)/5) ≤ 4-p.x/5 := by linarith only [h₀,h.xu]
  have hp := (down_le ..).trans (mul_le_mul hh h.low_slope (nonneg _) ((nonneg _).trans hh))
  linarith only [hp,h.lw]

lemma L : r q.L ≤ p.base := by
  have hv := (down_le ..).trans (mul_le_mul h.low_potential h.aLo (nonneg _)
    (zero_le_one.trans h.vpos))
  have hu := h.divide (n:=q.u+down q.lo q.a) (x:=p.u+p.v*p.a) (by rw [add]; exact add_le_add h.low_slope hv)
  have hf := floor (5*down q.f q.a) 4 (by decide)
  rw [times] at hf
  norm_num at hf
  have ha := (down_le ..).trans (mul_le_mul h.fl h.aLo (nonneg _) h.fpos.le)
  rw [Box.L,add,add,Point.base]
  linarith only [hu,h.term,hf,ha]

end Inside
end Tangential.CrestBox
