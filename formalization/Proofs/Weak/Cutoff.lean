module
public import Proofs.Weak.Fold

/-! Cutoff limits for both the full plane and a single period. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

def BoundedLimit (p : ℕ → Line) (a : ℝ) :=
  (∀ n, Continuous (p n)) ∧ (∃ C, ∀ n x, |p n x| ≤ C) ∧
   ∀ x, Tendsto (fun n => p n x) atTop (𝓝 a)

variable {p q : ℕ → Line} {a b : ℝ} {t : Option ℝ} {f : Field}

lemma BoundedLimit.const (a : ℝ) : BoundedLimit (fun _ _ => a) a :=
  ⟨fun _ => continuous_const,⟨|a|,fun _ _ => le_rfl⟩,fun _ => tendsto_const_nhds⟩

lemma tensor_limit (hf : IntegrableOn f (region t)) (hp : BoundedLimit p a)
    (hq : BoundedLimit q b) :
    Tendsto (fun n => ∫ x in region t, f x * tensor (p n) (q n) x)
      atTop (𝓝 ((∫ x in region t, f x) * (a*b))) := by
  obtain ⟨C,hC⟩ := hp.2.1
  obtain ⟨D,hD⟩ := hq.2.1
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  rw [← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence (fun x => |f x| * (C*D)) ?_
    (hf.abs.mul_const _) ?_ ?_
  · intro n
    exact hf.aestronglyMeasurable.mul
      (((hp.1 n).comp continuous_fst).mul ((hq.1 n).comp continuous_snd)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,tensor,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC _ _) (hD _ _) (abs_nonneg _) h0) (abs_nonneg _)
  · filter_upwards with x
    exact tendsto_const_nhds.mul ((hp.2.2 x.1).mul (hq.2.2 x.2))

def rate (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
def cutoff (n : ℕ) : Line := fun s => patch 1 (rate n*s)
def cutoffZ : Option ℝ → ℕ → Line
  | none => cutoff
  | some _ => fun _ _ => 1

lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
lemma rate_le (n : ℕ) : rate n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
lemma rate_lim : Tendsto rate atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma cutoff_compact (n : ℕ) : compactLine (cutoff n) := by
  constructor
  · have hc : ContDiff ℝ ∞ (fun s => rate n*s) := contDiff_const.mul contDiff_id
    exact (patch_reg 1).comp hc
  · simpa only [cutoff,smul_eq_mul] using! (patch_compact one_pos).comp_smul (rate_pos n).ne'

lemma cutoffZ_test (t : Option ℝ) (n : ℕ) : testZ t (cutoffZ t n) := by
  cases t with
  | none => exact cutoff_compact _
  | some T => exact ⟨contDiff_const,fun _ => rfl⟩

lemma cutoff_deriv (n : ℕ) (s : ℝ) :
    deriv (cutoff n) s = deriv (patch 1) (rate n*s) * rate n := by
  have h := (((patch_reg 1).differentiable (by simp) (rate n*s)).hasDerivAt.comp s
    ((hasDerivAt_id' _).const_mul (rate n))).deriv
  rw [mul_one] at h
  exact h

lemma cutoff_lim : BoundedLimit cutoff 1 := by
  refine ⟨fun n => (cutoff_compact n).1.continuous,?_,fun s => ?_⟩
  · obtain ⟨C,hC⟩ := (patch_compact one_pos).exists_bound_of_continuous (patch_reg 1).continuous
    exact ⟨C,fun n s => hC _⟩
  have ht : Tendsto (fun n => rate n*s) atTop (𝓝 0) := by simpa using rate_lim.mul_const s
  have hp : patch 1 0 = 1 := by
    unfold patch
    rw [ramp_right one_pos (by norm_num : (3:ℝ)*1/4 ≤ 0+1),ramp_left one_pos (by norm_num)]
    norm_num
  exact hp ▸ ((patch_reg 1).continuous.tendsto 0).comp ht

lemma cutoff_der_lim : BoundedLimit (fun n => deriv (cutoff n)) 0 := by
  have hc := (patch_reg 1).continuous_deriv (by simp)
  refine ⟨fun n => (cutoff_compact n).der.1.continuous,?_,fun s => ?_⟩
  · obtain ⟨C,hC⟩ := (patch_compact one_pos).deriv.exists_bound_of_continuous hc
    refine ⟨C,fun n s => ?_⟩
    change |deriv (cutoff n) s| ≤ C
    rw [cutoff_deriv,abs_mul,abs_of_pos (rate_pos n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (rate_le n)).trans (hC _)
  have ht : Tendsto (fun n => rate n*s) atTop (𝓝 0) := by simpa using rate_lim.mul_const s
  simp_rw [cutoff_deriv]
  simpa using! ((hc.tendsto _).comp ht).mul rate_lim

lemma cutoffZ_lim (t : Option ℝ) : BoundedLimit (cutoffZ t) 1 := by
  cases t
  · exact cutoff_lim
  · exact BoundedLimit.const 1

lemma cutoffZ_der_lim (t : Option ℝ) : BoundedLimit (fun n => deriv (cutoffZ t n)) 0 := by
  cases t
  · exact cutoff_der_lim
  · simpa [cutoffZ] using BoundedLimit.const 0

lemma IntPartial.x_zero {g : Field} (h : IntPartial t (1,0) f g) :
    ∫ x in region t, g x = 0 := by
  have h1 := tensor_limit h.derL1 cutoff_lim (cutoffZ_lim t)
  have h2 := (tensor_limit h.valL1 cutoff_der_lim (cutoffZ_lim t)).neg
  simp_rw [partial_x_test h.weak h.val h.der (cutoff_compact _) (cutoffZ_test _ _)] at h1
  simpa using tendsto_nhds_unique h1 h2

lemma IntPartial.y_zero {g : Field} (h : IntPartial t (0,1) f g) :
    ∫ x in region t, g x = 0 := by
  have h1 := tensor_limit h.derL1 cutoff_lim (cutoffZ_lim t)
  have h2 := (tensor_limit h.valL1 cutoff_lim (cutoffZ_der_lim t)).neg
  simp_rw [partial_y_test h.weak h.val h.der (cutoff_compact _) (cutoffZ_test _ _)] at h1
  simpa using tendsto_nhds_unique h1 h2

end Tangential

