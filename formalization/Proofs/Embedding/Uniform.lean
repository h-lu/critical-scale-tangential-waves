module
public import Proofs.Embedding.Square
public import Proofs.Kernel.Bound

/-! Pointwise interpolation using the full mass, the form and one mixed derivative. -/
public noncomputable section
namespace Tangential.StripTrace
open MeasureTheory Set Filter
open scoped ContDiff
variable {t : Option ℝ} {f g : Field} {c : Cells}

lemma mixed_mass (hd : ContDiff ℝ 2 f) (h : L2Cell t f)
    (hx : L2Cell t (dx f)) (hy : L2Cell t (dy f)) (hm : L2Cell t (dx (dy f))) :
    mass t (dy (dx (f*f))) ≤ 2*massNorm t f*massNorm t (dx (dy f)) +
      2*massNorm t (dx f)*massNorm t (dy f) := by
  have h1 := hd.differentiable (by decide)
  have h2 := diff_dx hd
  rw [dx_mul h1 h1,dy_add (h2.mul h1) (h1.mul h2),dy_mul h2 h1,dy_mul h1 h2,← commute hd]
  rw [show dx (dy f)*f + dx f*dy f + (dy f*dx f + f*dx (dy f)) =
    (dx (dy f)*f + f*dx (dy f)) + (dy f*dx f+dx f*dy f) by abel]
  apply (mass_add (t := t) _ _).trans (add_le_add (mass_pair h hm) (mass_pair hx hy))
  · exact (hm.integrable_mul h).add (h.integrable_mul hm)
  exact (hy.integrable_mul hx).add (hx.integrable_mul hy)

lemma pointwise (hc : c.Lines) (hd : ContDiff ℝ 2 f) (h : CellForm t (jet f))
    (hm : L2Cell t (dx (dy f))) (p : Pt) :
    |f p|^2 ≤ (2*(length t)⁻¹+2)*cellQ t (liftLine c.upper) (jet f) +
      2*massNorm t f*massNorm t (dx (dy f)) := by
  have hf : L2Cell t f := h.l2
  have hx : L2Cell t (dx f) := h.pair.1.derL2
  have hy : L2Cell t (dy f) := h.pair.2.derL2
  have ha : Allowed t f := h.pair.1.val
  have h1 := hd.differentiable (by decide)
  have hk : massNorm t f^2 + massNorm t (dx f)^2 + massNorm t (dy f)^2 ≤
      cellQ t (liftLine c.upper) (jet f) := hc.unit_coercive h
  have hl := (inv_pos.mpr (length_pos ha)).le
  have hb : mass t (dx (f*f)) ≤ 2*massNorm t f*massNorm t (dx f) := by
    rw [dx_mul h1 h1]; exact mass_pair hf hx
  have hb' : mass t (dy (f*f)) ≤ 2*massNorm t f*massNorm t (dy f) := by
    rw [dy_mul h1 h1]; exact mass_pair hf hy
  refine (mixed_bound hd ha hf hx hy hm p).trans ?_
  rw [cap,cap,mass_sq]
  have hi : massNorm t f^2 + mass t (dx (f*f)) ≤ 2*cellQ t (liftLine c.upper) (jet f) := by
    linarith only [hb,hk,sq_nonneg (massNorm t f-massNorm t (dx f)),
      sq_nonneg (massNorm t (dx f)),sq_nonneg (massNorm t (dy f))]
  linarith only [mul_le_mul_of_nonneg_left hi hl,mixed_mass hd hf hx hy hm,hb',hk,
    sq_nonneg (massNorm t f-massNorm t (dy f)),sq_nonneg (massNorm t (dx f)-massNorm t (dy f)),
    sq_nonneg (massNorm t (dx f)),sq_nonneg (massNorm t f)]

end Tangential.StripTrace

