module
public import Proofs.Crest.Barrier

/-! Both signs beyond the cutoff, by polynomial lower bounds and the weighted slope comparison. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace Point
variable {p : Point}

structure Tail (p : Point) : Prop extends p.Valid where
  far : 3 ≤ p.x
  low : 131/80 ≤ p.v
  high : p.v ≤ 1+p.x/4
  slope : 21/20 ≤ p.x*p.u
  convex : 0 ≤ p.w
  decay : p.x*p.a ≤ √(p.x*p.v)+3/4

namespace Tail
variable (h : p.Tail)
include h

lemma xpos' : 0 < p.x := by linarith only [h.far]

lemma first : p.R < 0 := by
  apply h.toValid.negative
  have hf : p.x*p.f ≤ p.x*p.v+1 := by
    linarith only [mul_le_mul_of_nonneg_left h.quadratic h.xpos,sq_nonneg (p.x*p.a-1)]
  have he := mul_lt_mul_of_pos_left h.energy h.xpos'
  have hx : 3/4 ≤ p.x*p.a := by
    have h₀ := mul_le_mul_of_nonneg_left h.low h.xpos
    by_contra! hu
    linarith only [he,hf,h₀,h.far,pow_le_pow_left₀ (mul_nonneg h.xpos h.apos.le) hu.le 2]
  unfold P
  exact sub_nonpos.mpr ((sub_nonpos.mpr hx).trans (div_nonneg one_pos.le (mul_nonneg (by norm_num) h.fpos.le)))

lemma J_bound : 2*p.a ≤ p.J := by
  have ha : 9*p.a/2 - 5*p.x*p.a^2/4 ≤ 27/20 := by
    linarith only [mul_le_mul_of_nonneg_right h.far (sq_nonneg p.a),sq_nonneg (5*p.a-3)]
  have ht := div_nonneg (zero_le_one.trans h.vpos) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.fpos.le)
  unfold J
  linarith only [h.quadratic,h.low,h.slope,ha,ht]

lemma amgm {r : ℝ} (hr : r^2 ≤ 5*p.v/4) :
    3*p.u - p.a*(2*p.a-r) ≤ p.D := by
  have he : r*p.a ≤ 5*p.a*p.f/4 + (p.u+p.v*p.a)/(4*p.f) := by
    have hv : 4*r*p.f ≤ 5*p.f^2+p.v := by
      linarith only [hr,sq_nonneg (5*p.f-2*r)]
    field_simp [h.fpos]
    linarith only [mul_le_mul_of_nonneg_left hv h.apos.le,h.upos]
  have ht := mul_le_mul_of_nonneg_right h.J_bound (sub_nonneg.mpr h.ab)
  have hb := mul_le_mul_of_nonneg_left h.ca (h.apos.le.trans h.ab)
  unfold D base
  linarith only [he,ht,hb,h.convex]

lemma small_rate : p.a ≤ 1.02 := by
  have hv : p.v ≤ (77/100)^2*p.x := by linarith only [h.high,h.far]
  have ht : √(p.x*p.v) ≤ 77/100*p.x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (by norm_num) h.xpos,
      by linarith only [mul_le_mul_of_nonneg_left hv h.xpos]⟩
  apply le_of_mul_le_mul_left _ h.xpos'
  linarith only [h.decay,ht,h.far]

lemma middle (hx : p.x ≤ 4) : 0 < p.D := by
  have he := h.amgm (r:=1.42) (by linarith only [h.low])
  have hh := mul_le_mul_of_nonneg_right hx h.upos.le
  have ha := h.small_rate
  linarith only [he,hh,h.slope,mul_le_mul_of_nonneg_left ha h.apos.le,ha]

lemma last (hx : 4 ≤ p.x) : 0 < p.D := by
  have hv := zero_le_one.trans h.vpos
  have hh := h.amgm (r:=√p.v) (by rw [Real.sq_sqrt hv]; linarith only [hv])
  have ht : 2*√(p.x*p.v) ≤ p.x*√p.v := by
    apply le_of_sq_le_sq _ (mul_nonneg h.xpos (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg h.xpos hv),Real.sq_sqrt hv]
    linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg h.xpos hv)]
  have hc : p.x*(2*p.a-√p.v) ≤ 3/2 := by linarith only [h.decay,ht]
  apply pos_of_mul_pos_right _ h.xpos
  linarith only [mul_le_mul_of_nonneg_left hh h.xpos,h.slope,h.small_rate,
    mul_le_mul_of_nonneg_left hc h.apos.le]

end Tail
end Point

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

theorem tail {s : ℝ} (hs : 0 < s) (hx : 3 ≤ s^2) :
    (point c f k s).R < 0 ∧ 0 < (point c f k s).D := by
  obtain ⟨hv,hu⟩ := start_tail h.lines hs.le hx
  have ht : (point c f k s).Tail := by
    refine ⟨h.valid hs.le,hx,hv,h.lines.V_upper _,hu,(Vconvex h.lines _).le,?_⟩
    simp only [point,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
    exact h.tail_rate hs
  exact ⟨ht.first,(le_total _ _).elim ht.middle ht.last⟩

end Law
end Tangential.Crest
