module
public import Proofs.LogLawFull

/-! The first angular derivative in graph coordinates is compact and
skew-adjoint relative to the mass coordinate. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {c : Cells} (b : Frame c T)

def Y := b.component 2

lemma Y_input (f : D T) : b.Y (b.input f) = D.embed ⟨_,f.good.second⟩ := by
  rw [Y,b.component_input]
  rfl

lemma Y_skew (x y : H T) : ⟪b.Y x,b.R y⟫ = -⟪b.R x,b.Y y⟫ := by
  refine b.input_dense.induction_on (p:=fun z => ⟪b.Y z,b.R y⟫ = -⟪b.R z,b.Y y⟫) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  refine b.input_dense.induction_on
    (p:=fun z => ⟪b.Y (b.input f),b.R z⟫ = -⟪b.R (b.input f),b.Y z⟫) y
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  rw [b.Y_input,b.Y_input,b.R_input,b.R_input,pair_of_ae (D.ae _) (D.ae _),
    pair_of_ae (D.ae _) (D.ae _)]
  have hk := f.good.mul g.good
  have hh := region_dy_zero (t:=some T) hk.diff ⟨b.pos,hk.period⟩ hk.localized.integrable
    hk.second.localized.integrable
  rw [dy_mul f.good.diff g.good.diff,
    integral_add' (f.good.second.l2.integrable_mul g.good.l2)
      (f.good.l2.integrable_mul g.good.second.l2)] at hh
  exact eq_neg_of_add_eq_zero_left hh

lemma Y_bound (x : H T) : ‖b.R x‖^2 + ‖b.Y x‖^2 ≤ ⟪x,b.R x⟫ := by
  refine b.input_dense.induction_on
    (p:=fun z => ‖b.R z‖^2 + ‖b.Y z‖^2 ≤ ⟪z,b.R z⟫) x
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro f
  have he := b.lines.unit_coercive (f.good.form b.pos)
  have hh := (f.good.strong b.pos b.lines.isUpper).value
  rw [b.R_input,b.Y_input,pair_of_ae (b.input_ae _) (D.ae _),
    ← massNorm_of_ae (D.ae _),← massNorm_of_ae (D.ae _),pair_comm]
  change N T f.val ^ 2 + N T (dy f.val) ^ 2 ≤ pair _ f.val (A c.upper f.val)
  rw [← hh]
  exact le_trans (add_le_add (le_add_of_nonneg_right (sq_nonneg _)) le_rfl) he

lemma compact_Y : IsCompactOperator b.Y := by
  apply (isCompactOperator_iff_image_ball_subset_compact b.Y.toLinearMap one_pos).mpr
  refine ⟨_,b.compact,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨f,hf⟩ := b.approximate x
  refine mem_closure_of_tendsto (b.Y.continuous.continuousAt.tendsto.comp hf) ?_
  filter_upwards [hf.eventually (Metric.isOpen_ball.mem_nhds hx)] with n hn
  have hu := (f n).good.regular b.pos b.lines.isUpper
  change b.Y (b.input (f n)) ∈ _
  rw [b.Y_input]
  refine ⟨_,hu.next.form,(hu.derivative_bound b.lines).trans ?_,D.ae _⟩
  rw [dist_zero_right,b.input_norm] at hn
  exact pow_le_one₀ (massNorm_nonneg _ _) hn.le

lemma J_bound (w x : H T) :
    ‖b.R x‖^2 + ‖b.Y x‖^2 ≤ ⟪b.J w x,b.R x⟫ + 2*‖b.B w‖*‖b.R x‖^2 := by
  have he : ‖b.prod w x‖ ≤ ‖b.B w‖ * ‖b.R x‖ := by
    rw [show b.prod w x = pointMul (b.B w) (b.R x) from rfl,← massNorm_of_ae (pointMul_ae ..)]
    exact (supField_mul ..).2
  rw [J_apply,inner_sub_left,real_inner_smul_left]
  have hh := (le_abs_self _).trans ((abs_real_inner_le_norm (b.prod w x) (b.R x)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
  linarith only [hh,b.Y_bound x]

end Tangential.Galerkin.Frame
