module
public import Proofs.Galerkin.Regular

/-! Bounds uniform on the finite spans, including compact interpolation. -/
public noncomputable section
namespace Tangential.Galerkin
open MeasureTheory StripTrace Set
open scoped ContDiff
variable {T : ℝ} {f g : Field} {c : Cells}

lemma nonneg (hc : c.Lines) (h : CellForm (some T) (jet f)) :
    0 ≤ E c.upper T f :=
  (show (0:ℝ) ≤ _ from add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans
    (hc.unit_coercive h)

lemma mass_E (hc : c.Lines) (h : CellForm (some T) (jet f)) :
    N T f ^ 2 ≤ E c.upper T f :=
  (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)).trans
    (hc.unit_coercive h)

lemma Strong.energy_bound (h : Strong c.upper T f) :
    E c.upper T f ≤ N T f * N T (A c.upper f) := by
  rw [h.value]
  exact (le_abs_self _).trans (pair_abs_le h.l2 h.image)

lemma Strong.l2_bound (h : Strong c.upper T f) (hc : c.Lines) :
    N T f ≤ N T (A c.upper f) := by
  have hh := (mass_E hc h.form).trans h.energy_bound
  nlinarith only [hh,massNorm_nonneg (some T) (A c.upper f)]

namespace Regular
variable (h : Regular c.upper T f) (hc : c.Lines)
include h hc

lemma derivative_bound : E c.upper T (dy f) ≤ N T (A c.upper f) ^ 2 := by
  have hr := h.tangential hc.isUpper.smooth
  rw [K] at hr
  have h0 := h.base.yy
  have he : N T (-dy (dy f)) = N T (dy (dy f)) := by
    simpa using massNorm_smul (-1) h0
  have hh : E c.upper T (dy f) ≤ N T (dy (dy f)) * N T (A c.upper f) := by
    rw [hr,← he]
    exact (le_abs_self _).trans (pair_abs_le h0.neg h.base.image)
  have hu : N T (dy f)^2 + N T (dx (dy f))^2 + N T (dy (dy f))^2 ≤
      E c.upper T (dy f) := hc.unit_coercive h.next.form
  nlinarith only [hu,hh,sq_nonneg (N T (dy f)),sq_nonneg (N T (dx (dy f))),
    sq_nonneg (N T (dy (dy f)) - N T (A c.upper f))]

lemma mixed_bound : N T (dx (dy f)) ≤ N T (A c.upper f) := by
  apply le_of_sq_le_sq _ (massNorm_nonneg _ _)
  refine le_trans ?_ (h.derivative_bound hc)
  exact (le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)).trans
    (hc.unit_coercive h.next.form)

lemma uniform (p : Pt) :
    |f p|^2 ≤ (2*T⁻¹+4)*N T f*N T (A c.upper f) := by
  have ht : 0 < T := h.base.allow.1
  refine (pointwise hc h.base.smooth h.base.form h.next.x p).trans ?_
  change (2*T⁻¹+2)*E c.upper T f + 2*N T f*N T (dx (dy f)) ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left h.base.energy_bound (by positivity))
    (mul_le_mul_of_nonneg_left (h.mixed_bound hc)
      (mul_nonneg (by norm_num) (massNorm_nonneg _ _)))).trans_eq (by ring)

lemma sup_bound (p : Pt) :
    |f p| ≤ Real.sqrt (2*T⁻¹+4)*N T (A c.upper f) := by
  have ht : 0 < T := h.base.allow.1
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (massNorm_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (N T (A c.upper f)),← mul_assoc]
  exact (h.uniform hc p).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.base.l2_bound hc) (by positivity)) (massNorm_nonneg _ _))

end Regular
end Tangential.Galerkin

