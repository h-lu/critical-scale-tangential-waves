module
public import Proofs.Barrier.Regional

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma lower_square {X d E t : ℝ} (hd : 0 < d) (hx : d ≤ X)
    (he : E ∈ Icc 0 (d/4)) (hs : X^2 = t^2+d^2) :
    (X-(d/2+E))^2 - t^2 ≤ 2*d^2 - d*X := by
  have hh : 0 ≤ X-(d/2+E) := by linarith only [hd,hx,he.2]
  have hu : X-(d/2+E) ≤ X-d/2 := by linarith only [he.1]
  linarith only [pow_le_pow_left₀ hh hu 2,hs,sq_nonneg d]

lemma upper_square {X d E C t : ℝ} (hc : 1 ≤ C) (hx : 0 ≤ X)
    (he : 0 ≤ E) (hs : X^2 = t^2+d^2) :
    C ≤ (X+(C+E))^2 - t^2 := by
  have hu : 0 ≤ C := zero_le_one.trans hc
  have hv : X+C ≤ X+(C+E) := by linarith
  linarith only [pow_le_pow_left₀ (add_nonneg hx hu) hv 2,hs,
    sq_nonneg d,mul_nonneg hx hu,mul_le_mul_of_nonneg_right hc hu]

lemma scale_identity {h y z t v : ℝ} (hh : 0 < h) (hz : z = h*v) :
    -(h^3)*y + z^2 - t^2 = h^2 * (v^2 - (t/h)^2 - h*y) := by
  rw [hz]
  field_simp
  ring

namespace Setup
variable {g : Geometry} (b : Setup g) {h : ℝ}

lemma lower (hh : h ∈ Ioo 0 b.width) (x : Pt) (hx : x ∈ g.Ω) :
    -(h^3)*lap (b.lo h) x + (b.lo h x-g.p x)^2 - g.q x ^ 2 ≤ 0 := by
  rw [scale_identity hh.1 (b.lo_eq h x),b.lap_lo hh.1 hx]
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  have hl := lower_square b.pos (show b.d ≤ b.X h x from le_R ..)
    (b.charge_mem hh.1 (subset_closure hx)) (R_sq ..)
  have hm := (le_total |g.q x| b.d).elim (b.near_lower hh hx) (b.far_lower hh hx)
  linarith only [hl,hm,neg_le_abs (b.L h x),le_abs_self (b.G h x)]

lemma upper (hh : h ∈ Ioo 0 b.width) (x : Pt) (hx : x ∈ g.Ω) :
    0 ≤ -(h^3)*lap (b.hi h) x + (b.hi h x-g.p x)^2 - g.q x ^ 2 := by
  rw [scale_identity hh.1 (b.hi_eq h x),b.lap_hi hh.1 hx]
  apply mul_nonneg (sq_nonneg _)
  have hl := upper_square b.cpos (show 0 ≤ b.X h x from (R_pos b.pos _).le)
    (b.charge_mem hh.1 (subset_closure hx)).1 (R_sq ..)
  unfold C at hl ⊢
  linarith only [hl,(b.n_mem h hx).2,(le_abs_self _).trans (b.l_coarse hh hx),
    (le_abs_self _).trans (b.g_coarse hh hx),b.mone]

def pair (hh : h ∈ Ioo 0 b.width) : Iteration.Pair g h where
  geo := b.geo
  pos := hh.1
  l := b.lo h
  v := b.hi h
  lo := classical_of_smooth (b.smooth_lo h)
  hi := classical_of_smooth (b.smooth_hi h)
  left := b.left hh.1
  right := b.right hh.1
  ordered := b.ordered hh.1
  δ := h*(b.d/4)
  small := mul_pos hh.1 (div_pos b.pos (by norm_num))
  gap := b.gap hh.1
  lower := b.lower hh
  upper := b.upper hh

theorem bounded_solution (hh : h ∈ Ioo 0 b.width) :
    ∃ u, g.Solution h u ∧ ∀ x ∈ g.closed, b.lo h x ≤ u x ∧ u x ≤ b.hi h x :=
  (b.pair hh).answer

end Setup

end Tangential.Wall.Barrier
