module
public import Proofs.CrestBox.Region

/-! The curvature, central slope and logarithmic rates throughout a closed box. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest
namespace Inside
variable {p : Point} {q : Box} (h : Inside p q)
include h

lemma exp₁ : p.a*p.x/2 ≤ r q.exp₁ ∧ r q.exp₁ ≤ 4 := by
  have ha := ceil (up q.A q.X) 2 (by decide)
  have hb := div_cap (up q.A q.X) 2 (by decide)
  norm_num only [Nat.cast_ofNat, mul_one] at ha hb
  have hl := mul_le_mul h.au h.xu h.xpos (nonneg _)
  have hu := mul_le_mul h.acap h.xcap (nonneg _) (by norm_num)
  unfold Box.exp₁
  constructor
  · linarith only [hl,up_ge q.A q.X,ha]
  linarith only [hu,up_cap q.A q.X,hb,err]

lemma exp₂ : 5*p.x/6 ≤ r q.exp₂ ∧ r q.exp₂ ≤ 4 := by
  have ha := ceil (5*q.X) 6 (by decide)
  have hb := div_cap (5*q.X) 6 (by decide)
  rw [times] at ha hb
  norm_num only [Nat.cast_ofNat, mul_one] at ha hb
  unfold Box.exp₂
  constructor <;> linarith only [h.xu,h.xcap,ha,hb,err]

lemma exp₃ : 21*p.x/20 ≤ r q.exp₃ ∧ r q.exp₃ ≤ 4 := by
  have ha := ceil (21*q.X) 20 (by decide)
  have hb := div_cap (21*q.X) 20 (by decide)
  rw [times] at ha hb
  norm_num only [Nat.cast_ofNat, mul_one] at ha hb
  unfold Box.exp₃
  constructor <;> linarith only [h.xu,h.xcap,ha,hb,err]

lemma curvature : p.c ≤ r q.C := by
  rw [Box.C,minimum,maximum,trunc,trunc,add,one,show r (8*S/3) = 8/3 by norm_num [r,S]]
  refine le_min (h.ca.trans h.au) (h.curv.trans (max_le_max (le_max_of_le_right ?_) (le_max_of_le_right ?_)))
  · have he := (mul_le_mul h.fu (Real.exp_le_exp.mpr h.exp₁.1) (exp_pos _).le (nonneg _)).trans
      (raise_ge _ _ h.exp₁.2)
    linarith only [he,h.aLo]
  exact sub_le_sub ((mul_le_mul h.fu (Real.exp_le_exp.mpr h.exp₂.1)
    (exp_pos _).le (nonneg _)).trans (raise_ge _ _ h.exp₂.2)) le_rfl

lemma central : p.G ≤ r q.G := by
  rw [Box.G,minimum,show r (65*S/9) = 65/9 by norm_num [r,S]]
  exact le_min h.cap (h.slope.trans ((mul_le_mul
    ((mul_le_mul h.au h.fu h.fpos.le (nonneg _)).trans (up_ge ..))
      (Real.exp_le_exp.mpr h.exp₃.1) (exp_pos _).le (nonneg _)).trans (raise_ge _ _ h.exp₃.2)))

lemma bound_b : p.b ≤ r q.B := by
  have ha := ceil (153*S+13*q.G) 100 (by decide)
  have hb := ceil q.G 2 (by decide)
  rw [add,times,times,one] at ha
  norm_num only [Nat.cast_ofNat, mul_one] at ha hb
  rw [Box.B,minimum,add_assoc,add (5*S/8),show r (5*S/8) = 5/8 by norm_num [r,S]]
  refine h.rate.trans (min_le_min ?_ ?_) <;> linarith only [ha,hb,h.central]

lemma bound_l : p.l ≤ r q.H := by
  have he := ceil (7*q.G) 50 (by decide)
  rw [times] at he
  norm_num at he
  rw [Box.H,minimum,maximum,add_assoc,add,
    show r (21*S/10) = 21/10 by norm_num [r,S],
    show r (5*S/4) = 5/4 by norm_num [r,S],
    show r (9*S/8) = 9/8 by norm_num [r,S]]
  refine le_min h.ell.1 (h.ell.2.trans (max_le_max le_rfl ?_))
  linarith only [he,h.central]

end Inside
end Tangential.CrestBox
