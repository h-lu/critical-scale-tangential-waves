module
public import Proofs.Ends.Ramp

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

abbrev H := halfRegion none
lemma H_open : IsOpen H := isOpen_lt continuous_const continuous_snd
lemma H_mem : ∀ᵐ x ∂volume.restrict H, 0 < x.2 := ae_restrict_mem H_open.measurableSet

def mult (φ : Field) (a : Line) : Field := φ * tensor 1 a
lemma mult_val (φ : Field) (a : Line) (x : Pt) : mult φ a x = φ x*a x.2 := by
  simp [mult,tensor]

variable {φ : Field} {a : Line} {e : ℝ}
lemma mult_reg (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (mult φ a) := by
  simp only [show mult φ a = _ from funext (mult_val φ a)]
  exact hφ.mul (ha.comp contDiff_snd)

lemma mult_compact (hφ : HasCompactSupport φ) (a : Line) : HasCompactSupport (mult φ a) :=
  hφ.mul_right

lemma mult_der (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) :
    dx (mult φ a) = mult (dx φ) a ∧ dy (mult φ a) = mult (dy φ) a + mult φ (deriv a) := by
  have h : Differentiable ℝ (tensor 1 a) := by
    rw [show tensor 1 a = a ∘ Prod.snd by ext; simp [tensor]]
    exact (ha.differentiable (by simp)).comp
      (differentiable_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ))
  unfold mult
  rw [dx_mul (hφ.differentiable (by simp)) h,dy_mul (hφ.differentiable (by simp)) h,
    dx_tensor,dy_tensor]
  simp [show tensor 0 a = 0 by ext; simp [tensor]]

lemma cut_test (he : 0 < e) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    testOn H (mult φ (ramp e)) := by
  refine ⟨mult_reg hφ (ramp_reg e),mult_compact hk _,?_⟩
  have hh : tsupport (mult φ (ramp e)) ⊆ {x : Pt | e/4 ≤ x.2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_snd)
    intro x hx
    by_contra hn
    exact hx (by rw [mult_val,ramp_left he (le_of_not_ge hn),mul_zero])
  exact fun x hx => lt_of_lt_of_le (by positivity : 0 < e/4) (hh hx)

lemma cut_lim {g : Field} (hg : IntegrableOn g H) :
    Tendsto (fun n => ∫ x in H, g x * ramp (rate n) x.2) atTop (𝓝 (∫ x in H, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |g x|) (fun n =>
    hg.aestronglyMeasurable.mul (((ramp_reg _).continuous.comp continuous_snd).aestronglyMeasurable))
    hg.abs (fun n => ?_) ?_
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ramp_abs _ _)
  filter_upwards [H_mem] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [rate_lim.eventually (gt_mem_nhds hx)] with n hn
  rw [ramp_right (rate_pos n) (by linarith),mul_one]

lemma cut_der_lim {v : Field} (hv : MemLp v 2 (volume.restrict H))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hz : ∀ s, φ (s,0) = 0) :
    Tendsto (fun n => ∫ x in H, v x * mult φ (deriv (ramp (rate n))) x) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := vertical_est hφ hk
  obtain ⟨K,hK,hD⟩ := ramp_bound
  let b : Field := (tsupport φ).indicator (fun _ => B*K)
  have hi : MemLp b 2 volume := memLp_indicator_const _
    (isClosed_tsupport φ).measurableSet.nullMeasurableSet _ (Or.inr hk.isCompact.measure_lt_top.ne)
  rw [show (0:ℝ) = ∫ _x in H, (0:ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun x => |v x| * b x) ?_
    (hv.norm.integrable_mul (hi.restrict H) |>.congr (by filter_upwards; simp)) ?_ ?_
  · intro n
    simp only [mult_val]
    exact hv.aestronglyMeasurable.mul
      (hφ.continuous.mul (((ramp_reg _).continuous_deriv (by simp)).comp continuous_snd)).aestronglyMeasurable
  · intro n
    filter_upwards [H_mem] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [mult_val]
    by_cases hf : x ∈ tsupport φ
    · rw [show b x = B*K from indicator_of_mem hf _]
      rcases le_total (rate n) x.2 with h1|h1
      · rw [rampD_off (rate_pos n) (.inr h1),mul_zero,abs_zero]; positivity
      have hb := h x 0
      rw [hz, sub_zero,sub_zero,abs_of_pos hx] at hb
      rw [abs_mul]
      refine (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left h1 hB)) (hD _ (rate_pos n) _)
        (abs_nonneg _) (mul_nonneg hB (rate_pos n).le)).trans ?_
      exact le_of_eq (by have := rate_pos n; field_simp)
    simp [b,hf,image_eq_zero_of_notMem_tsupport hf]
  filter_upwards [H_mem] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [rate_lim.eventually (gt_mem_nhds hx)] with n hn
  rw [mult_val,rampD_off (rate_pos n) (.inr hn.le),mul_zero,mul_zero]

end Tangential.Ends
