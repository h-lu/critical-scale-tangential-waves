module
public import Proofs.CrestBox.Exp

/-! Real constraints inherited by every box containing the point under consideration. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest

structure Hyp (p : Point) : Prop extends p.Valid where
  lv : 1 + p.x/4 - p.x^2/80 ≤ p.v
  hv : p.v ≤ 1 + p.x/4 - p.x^2/128
  lu : (1-p.x/10)/2 ≤ p.u
  lw : (1-p.x/5)*p.u ≤ p.w
  curv : p.c ≤ max (p.f*exp (p.a*p.x/2)-1-p.a) (p.f*exp (5*p.x/6)-8/3)
  slope : p.G ≤ p.a*p.f*exp (21*p.x/20)
  cap : p.G ≤ 65/9
  rate : p.b ≤ min ((153+13*p.G)/100) (5/8+p.G/2)
  ell : p.l ≤ 21/10 ∧ p.l ≤ max (5/4) (9/8+7*p.G/50)

structure Inside (p : Point) (q : Box) : Prop extends Hyp p where
  xl : r q.x ≤ p.x
  xu : p.x ≤ r q.X
  aLo : r q.a ≤ p.a
  au : p.a ≤ r q.A
  fl : r q.f ≤ p.f
  fu : p.f ≤ r q.F
  xcap : r q.X ≤ 3
  acap : r q.A ≤ 5/3

lemma initial {c : Cells} {f k : Line} (h : Law c f k) {s : ℝ} (hs : 0 < s) (hx : s^2 ≤ 3) :
    Inside (point c f k s) Box.start := by
  have hu := h.lines
  have ht := h.f_rate self_mem_Ici hs.le hs.le
  have he := h.fcm.bound h.fc s
  refine ⟨⟨h.valid hs.le,?_,?_,hu.slopeV_lower _,hu.V_d2_lower _,h.c_upper hs.le,h.slope_upper s,
      h.central_slope.le,h.b_upper s,h.ell hs.le⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [point,← pow_mul]
    exact hu.V_lower _
  · simp only [point,← pow_mul]
    exact hu.V_box_upper hx
  all_goals norm_num [point,r,Box.start,S]
  all_goals linarith only [h.fp_rate s,h.fp s,sq_nonneg s,hx,ht,he,h.central_height,h.central_rate]

namespace Inside
variable {p : Point} {q : Box} (h : Inside p q)
include h

lemma hiF : 0 < r q.F := h.fpos.trans_le h.fu
lemma hiA : 0 < r q.A := h.apos.trans_le h.au

lemma low_potential : r q.lo ≤ p.v := by
  have hx := h.xl.trans (h.xu.trans h.xcap)
  have h₁ : q.x ≤ 20*S := le.mp (by rw [times,one]; norm_num; linarith only [hx])
  have hu := floor (down q.x (20*S-q.x)) 80 (by decide)
  have hd := down_le q.x (20*S-q.x)
  rw [sub h₁,times,one] at hd
  norm_num at hd hu
  rw [Box.lo,add,one]
  have hh := mul_nonneg (sub_nonneg.mpr h.xl)
    (show 0 ≤ 20-p.x-r q.x by linarith only [hx,h.xu,h.xcap])
  linarith only [hu,hd,hh,h.lv]

lemma high_potential : p.v ≤ r q.hi := by
  have h₁ : q.X ≤ 32*S := le.mp (by rw [times,one]; norm_num; linarith only [h.xcap])
  have hu := ceil (up q.X (32*S-q.X)) 128 (by decide)
  have hd := up_ge q.X (32*S-q.X)
  rw [sub h₁,times,one] at hd
  norm_num at hd hu
  rw [Box.hi,add_assoc,add,one]
  have hh := mul_nonneg (sub_nonneg.mpr h.xu)
    (show 0 ≤ 32-p.x-r q.X by linarith only [h.xu,h.xcap])
  linarith only [hu,hd,hh,h.hv]

lemma ten : q.X ≤ 10*S := le.mp (by rw [times,one]; norm_num; linarith only [h.xcap])

lemma low_slope : r q.u ≤ p.u := by
  have hh := floor (10*S-q.X) 20 (by decide)
  rw [sub h.ten,times,one] at hh
  norm_num at hh
  unfold Box.u
  linarith only [hh,h.lu,h.xu]

end Inside
end Tangential.CrestBox
