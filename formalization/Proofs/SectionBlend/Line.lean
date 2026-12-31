module
public import Proofs.SectionBlend.Rates

/-! Smooth coefficients with bounded derivatives on the fast normal or tangential coordinate. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

variable {ι : Type*} {a : ι → ℝ} {f : Line}

structure RegularLine (f : Line) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounds : ∀ k, ∃ C > 0, ∀ z, |iteratedDeriv k f z| ≤ C

lemma regular_off {R : ℝ} (hf : ContDiff ℝ ∞ f)
    (ho : ∀ z ∉ Icc (-R) R, ∃ c : ℝ, |c| ≤ 1 ∧ f =ᶠ[𝓝 z] fun _ => c) : RegularLine f := by
  refine ⟨hf,fun k => ?_⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv k (by simp)).continuousOn
  refine ⟨|B|+1,by positivity,fun z => ?_⟩
  by_cases h : z ∈ Icc (-R) R
  · rw [← Real.norm_eq_abs]
    exact (hB _ h).trans ((le_abs_self _).trans (lt_add_one _).le)
  obtain ⟨c,hc,he⟩ := ho z h
  rw [he.iteratedDeriv_eq,iteratedDeriv_const]
  split_ifs
  · exact hc.trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [abs_zero]
  positivity

lemma regular_ramp : RegularLine (ramp (1/2)) := by
  apply regular_off (R:=1) (ramp_reg _)
  intro z hz
  rcases not_and_or.mp hz with h|h
  · refine ⟨0,by simp,?_⟩
    filter_upwards [gt_mem_nhds (not_le.mp h)] with t ht using
      ramp_left (by norm_num) (by linarith)
  refine ⟨1,by simp,?_⟩
  filter_upwards [lt_mem_nhds (not_le.mp h)] with t ht using
    ramp_right (by norm_num) (by linarith)

lemma RegularLine.scaled (hf : RegularLine f) (ha : ∀ i, |a i| ≤ 1) (k : ℕ) :
    ∃ C > 0, ∀ i z, |iteratedDeriv k (fun x => f (a i*x)) z| ≤ C := by
  obtain ⟨C,hC,hb⟩ := hf.bounds k
  refine ⟨C,hC,fun i z => ?_⟩
  rw [iteratedDeriv_comp_const_mul (contDiff_infty.mp hf.smooth k),abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (ha i))).trans (hb _)

lemma RegularLine.vertical (hf : RegularLine f) (ha : ∀ i, |a i| ≤ 1) :
    Control 0 (fun i p => f (a i * p.2)) := by
  refine ordered (fun _ => hf.smooth.comp (contDiff_const.mul contDiff_snd)) (fun i j => ?_)
  obtain ⟨C,hC,hb⟩ := hf.scaled ha j
  refine ⟨C,hC,fun n p => ?_⟩
  simp only [mixed,iteratedDeriv_const (n:=i),zero_mul,exp_zero,mul_one]
  split_ifs
  · exact hb _ _
  exact (abs_zero.trans_le hC.le)

lemma RegularLine.horizontal (hf : RegularLine f) (ha : ∀ i, |a i| ≤ 1) :
    Control 0 (fun i p => f (a i * p.1)) := by
  refine ordered (fun _ => hf.smooth.comp (contDiff_const.mul contDiff_fst)) (fun i j => ?_)
  obtain ⟨C,hC,hb⟩ := hf.scaled ha i
  refine ⟨C,hC,fun n p => ?_⟩
  by_cases hj : j = 0
  · simp only [mixed,hj,iteratedDeriv_zero,zero_mul,exp_zero,mul_one]
    exact hb _ _
  simpa only [mixed,iteratedDeriv_const (n:=j),hj,↓reduceIte,iteratedDeriv_fun_const_zero,
    abs_zero,zero_mul,exp_zero,mul_one] using hC.le

end Tangential.SectionBlend
