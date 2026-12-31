module
public import Proofs.Wall.Weak

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {e : ℝ}

lemma ramp_abs (e y : ℝ) : |ramp e y| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma rampD_off (he : 0 < e) {y : ℝ} (hy : y ≤ 0 ∨ e ≤ y) :
    deriv (ramp e) y = 0 := by
  rcases hy with h | h
  · have hh : ramp e =ᶠ[𝓝 y] 0 := by
      filter_upwards [gt_mem_nhds (show y < e/4 by linarith)] with z hz using ramp_left he hz.le
    rw [hh.deriv_eq]; simp
  have hh : ramp e =ᶠ[𝓝 y] 1 := by
    filter_upwards [lt_mem_nhds (show 3*e/4 < y by linarith)] with z hz using ramp_right he hz.le
  rw [hh.deriv_eq]; simp

lemma ramp_der (he : 0 < e) (y : ℝ) :
    deriv (ramp e) y = deriv (ramp 1) (y/e) / e := by
  have h : ramp e = fun t => ramp 1 (e⁻¹ * t) := by
    ext t; unfold ramp; congr 1; field_simp
  rw [h,deriv_comp_mul_left,smul_eq_mul,inv_mul_eq_div,inv_mul_eq_div]

lemma ramp_bound : ∃ K : ℝ, 0 < K ∧ ∀ e, 0 < e → ∀ y, |deriv (ramp e) y| ≤ K/e := by
  have hd : Continuous (deriv (ramp 1)) := (ramp_reg 1).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨|B|+1,by positivity,fun e he y => ?_⟩
  rw [ramp_der he,abs_div,abs_of_pos he]
  apply div_le_div_of_nonneg_right _ he.le
  by_cases hy : y/e ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hB _ hy).trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
  rw [rampD_off one_pos (by simp [mem_Icc] at hy; grind),abs_zero]
  positivity

lemma vertical_est {f : Field} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    ∃ K, 0 ≤ K ∧ ∀ x : Pt, ∀ y, |f x - f (x.1,y)| ≤ K*|x.2-y| := by
  obtain ⟨K,hK⟩ := (Trace.compact_y hf hk).exists_bound_of_continuous
    (contDiff_dy (m:=0) hf (by decide)).continuous
  simp only [Real.norm_eq_abs] at hK
  exact ⟨K,(abs_nonneg _).trans (hK 0), fun x y => line_dist_le
    (g := fun t => f (x.1,t)) (h := fun t => dy f (x.1,t))
    (fun z => slice_y (hf.differentiable one_ne_zero) (x.1,z)) (fun z => hK _) x.2 y⟩

end Tangential.Ends
