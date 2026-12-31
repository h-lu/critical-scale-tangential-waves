module
public import Proofs.Kernel.Fatou

/-! Derivatives in L² obtained by testing the squared field twice. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff
variable {t : Option ℝ} {U W v f g : Field} {V : Line} {B : ℝ}

lemma gradient_l2 (hf : ContDiff ℝ 2 f) (ha : Allowed t f) (hi : L2Cell t f)
    (hg : Continuous g) (hj : IntegrableOn g (region t)) (he : ∀ x, -(f x * lap f x) ≤ g x) :
    L2Cell t (dx f) ∧ L2Cell t (dy f) := by
  let G := (2:ℝ) • g
  have hn (x : Pt) : dx f x ^ 2 + dy f x ^ 2 ≤ lap (f*f) x + G x := by
    rw [lap_mul hf hf]
    simp only [G,Pi.smul_apply,smul_eq_mul]
    linarith only [he x,sq_nonneg (dx f x),sq_nonneg (dy f x)]
  have hk := lap_integrable (hf.mul hf) (ha.mul ha) (hi.integrable_mul hi)
    (show Continuous G from continuous_const.smul hg) (hj.const_mul 2)
    (fun x => (by positivity : 0 ≤ dx f x^2+dy f x^2).trans (hn x))
  refine ⟨(memLp_two_iff_integrable_sq (diff_dx hf).continuous.aestronglyMeasurable).mpr ?_,
    (memLp_two_iff_integrable_sq (diff_dy hf).continuous.aestronglyMeasurable).mpr ?_⟩
  · refine hk.mono' ((diff_dx hf).continuous.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hn x)
  refine hk.mono' ((diff_dy hf).continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hn x)

lemma CellKernel.lap (hv : CellKernel t U v) : Tangential.lap v = (2:ℝ) • (U*v) := by
  ext x
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  linarith only [hv.2.2.2 x]

lemma CellKernel.smooth (hv : CellKernel t U v) (hu : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ v := by
  let F : ℂ × ℝ → ℝ := fun x => 2*(U (coord x.1)*x.2)
  have he : ContDiff ℝ ∞ F := contDiff_const.mul
    ((hu.comp (coord.contDiff.comp contDiff_fst)).mul contDiff_snd)
  exact semilinear_smooth hv.1 he fun z => by rw [hv.lap]; rfl

lemma CellKernel.gradient (hv : CellKernel t U v) (hb : ∀ x, -B ≤ U x) :
    L2Cell t (dx v) ∧ L2Cell t (dy v) := by
  apply gradient_l2 hv.1 hv.2.1 hv.2.2.1
    (g := fun x => 2*B*v x^2) (continuous_const.mul (hv.1.continuous.pow _))
    (hv.2.2.1.integrable_sq.const_mul _)
  intro x
  rw [hv.lap,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (v x))]

lemma CellKernel.mixed (hv : CellKernel t U v) (hu : ContDiff ℝ ∞ U)
    (hb : ∀ x, -B ≤ U x) (hd : BoundedField (dy U)) :
    L2Cell t (dx (dy v)) ∧ L2Cell t (dy (dy v)) := by
  have hh := hv.smooth hu
  have h1 := (hv.gradient hb).2
  obtain ⟨C,hC⟩ := hd
  let g : Field := fun x => (2*B+1)*(dy v x)^2 + C^2*v x^2
  have hj : IntegrableOn g (region t) := (h1.integrable_sq.const_mul _).add
    (hv.2.2.1.integrable_sq.const_mul _)
  have hc : Continuous g := (continuous_const.mul ((dy_smooth hh).continuous.pow _)).add
    (continuous_const.mul (hv.1.continuous.pow _))
  apply gradient_l2 (c2 (dy_smooth hh)) (hv.2.1.dy (hv.1.differentiable (by decide))) h1 hc hj
  intro x
  rw [lap_dy hh,hv.lap,dy_smul,dy_mul (hu.differentiable (by simp)) (hh.differentiable (by simp))]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,g]
  have hs : (dy U x)^2 ≤ C^2 := sq_le_sq.mpr ((hC x trivial).trans (le_abs_self _))
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (v x)),
    sq_nonneg (dy v x+dy U x*v x),mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (dy v x))]

end Tangential

