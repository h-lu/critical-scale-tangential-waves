module
public import Proofs.Counts.Test

/-! Testing a nonnegative L¹ function with positive Laplacian against
products of expanding cutoffs. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

lemma cutoff_nonneg (n : ℕ) (s : ℝ) : 0 ≤ cutoff n s := by
  unfold cutoff patch
  rcases le_total (rate n*s) 0 with h|h
  · rw [ramp_left one_pos (x := rate n*s) (by linarith),sub_zero]
    exact Real.smoothTransition.nonneg _
  rw [ramp_right one_pos (x := rate n*s+1) (by linarith),sub_nonneg]
  exact Real.smoothTransition.le_one _

lemma cutoffZ_nonneg (t : Option ℝ) (n : ℕ) (s : ℝ) : 0 ≤ cutoffZ t n s := by
  cases t
  · exact cutoff_nonneg _ _
  · exact zero_le_one

lemma cutoff_second (n : ℕ) (s : ℝ) : deriv (deriv (cutoff n)) s =
    deriv (deriv (patch 1)) (rate n*s)*rate n*rate n := by
  have h : compactLine (patch 1) := ⟨patch_reg _,patch_compact one_pos⟩
  have h1 := (((h.der.1.differentiable (by simp) (rate n*s)).hasDerivAt.comp s
    ((hasDerivAt_id' _).const_mul (rate n))).mul_const (rate n)).deriv
  rw [mul_one] at h1
  rw [show deriv (cutoff n) = _ from funext (cutoff_deriv n)]
  exact h1

lemma cutoff_second_lim : BoundedLimit (fun n => deriv (deriv (cutoff n))) 0 := by
  have h : compactLine (patch 1) := ⟨patch_reg _,patch_compact one_pos⟩
  have hc := h.der.der.1.continuous
  refine ⟨fun n => (cutoff_compact n).der.der.1.continuous,?_,fun s => ?_⟩
  · obtain ⟨C,hC⟩ := h.der.der.2.exists_bound_of_continuous hc
    refine ⟨C,fun n s => ?_⟩
    change |deriv (deriv (cutoff n)) s| ≤ C
    rw [cutoff_second,abs_mul,abs_mul,abs_of_pos (rate_pos n)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (rate_pos n).le) (rate_le n)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (rate_le n)).trans (hC _))
  have ht : Tendsto (fun n => rate n*s) atTop (𝓝 0) := by simpa using rate_lim.mul_const s
  simp_rw [cutoff_second]
  simpa using! (((hc.tendsto _).comp ht).mul rate_lim).mul rate_lim

lemma cutoffZ_second_lim (t : Option ℝ) : BoundedLimit (fun n => deriv (deriv (cutoffZ t n))) 0 := by
  cases t
  · exact cutoff_second_lim
  · simpa [cutoffZ] using BoundedLimit.const 0

variable {t : Option ℝ} {f : Field}

lemma Allowed.eq_zero (ha : Allowed t f) (hf : Continuous f)
    (he : f =ᵐ[volume.restrict (region t)] 0) : f = 0 := by
  have h0 : EqOn f 0 (closure (region t)) :=
    (Measure.eqOn_of_ae_eq he hf.continuousOn continuous_zero.continuousOn
      (by rw [(region_open t).interior_eq]; exact subset_closure)).closure hf continuous_zero
  cases t with
  | none => exact funext fun x => h0 (subset_closure (mem_univ x))
  | some T =>
    obtain ⟨ht,hp⟩ := ha
    rw [region_prod,spanZ,closure_prod_eq,closure_univ,closure_Ioo ht.ne] at h0
    funext x
    obtain ⟨y,hy,he⟩ := (hp.fiber x.1).exists_mem_Ico ht x.2 0
    rw [zero_add] at hy
    exact he.trans (@h0 (x.1,y) ⟨mem_univ _,Ico_subset_Icc_self hy⟩)

lemma lap_positive_zero (ha : Allowed t f) (hf : ContDiff ℝ 2 f)
    (hi : IntegrableOn f (region t)) (h0 : ∀ x, 0 ≤ f x)
    {a : ℝ} (hp : 0 < a) (he : ∀ x, a*f x ≤ lap f x) : f = 0 := by
  have ht := (tensor_limit hi cutoff_second_lim (cutoffZ_lim t)).add
    (tensor_limit hi cutoff_lim (cutoffZ_second_lim t))
  have hl := (tensor_limit hi cutoff_lim (cutoffZ_lim t)).const_mul a
  have hle := le_of_tendsto_of_tendsto hl ht (Eventually.of_forall (fun n => by
    dsimp only
    rw [← lap_test hf ha (cutoff_compact n) (cutoffZ_test t n),← integral_const_mul]
    refine integral_mono ((tensor_int hf.continuous (cutoff_compact n)
      (cutoffZ_test t n)).const_mul a)
      (tensor_int (cont_lap hf) (cutoff_compact n) (cutoffZ_test t n)) ?_
    intro x
    dsimp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he x) (mul_nonneg (cutoff_nonneg _ _) (cutoffZ_nonneg _ _ _))))
  simp only [mul_zero,add_zero,mul_one] at hle
  have hn := integral_nonneg (f := f) (μ := volume.restrict (region t)) h0
  have hh := le_antisymm (nonpos_of_mul_nonpos_right hle hp) hn
  exact ha.eq_zero hf.continuous ((integral_eq_zero_iff_of_nonneg (f := f) h0 hi).mp hh)

end Tangential

