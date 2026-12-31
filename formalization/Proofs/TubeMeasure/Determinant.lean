module
public import Proofs.TubeMeasure.Derivative

/-! The absolute Jacobian does not depend on the orientation of the parametrization. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

variable {g : Geometry} {h : ℝ}

lemma plane_det (A : Pt →L[ℝ] Pt) :
    A.det = (A (1,0)).1*(A (0,1)).2 - (A (0,1)).1*(A (1,0)).2 := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

lemma frame_det (hg : g.Admissible) (t : ℝ) :
    |(deriv g.γ t).1*(g.normal t).2 - (g.normal t).1*(deriv g.γ t).2| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg _) one_pos.le).mp
  rw [sq_abs]
  have hh (x y : Pt) :
      (x.1*y.2-y.1*x.2)^2 = mag x ^ 2 * mag y ^ 2 - dot2 y x ^ 2 := by
    rw [mag_sq,mag_sq,dot2]; ring
  rw [hh,hg.unit,hg.frame.n_unit,hg.frame.orthogonal]
  norm_num

lemma jacobian (hg : g.Admissible) (hh : 0 < h) {p : Pt} (hp : 0 < factor g h p) :
    |(matrix g h p).det| = h * factor g h p := by
  have he : (matrix g h p).det = h * factor g h p *
      ((deriv g.γ p.1).1*(g.normal p.1).2 - (g.normal p.1).1*(deriv g.γ p.1).2) := by
    rw [plane_det]
    simp [apply_matrix]
    ring
  rw [he,abs_mul,abs_of_pos (mul_pos hh hp),frame_det hg,mul_one]

lemma matrix_injective (hg : g.Admissible) (hh : 0 < h) {p : Pt}
    (hp : 0 < factor g h p) : Function.Injective (matrix g h p) := by
  have he : (matrix g h p).det ≠ 0 := abs_pos.mp ((jacobian hg hh hp).symm ▸ mul_pos hh hp)
  exact (LinearMap.ker_eq_bot (f:=(matrix g h p).toLinearMap)).mp
    (by_contradiction fun hk => he (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk))

end Tangential.TubeMeasure
