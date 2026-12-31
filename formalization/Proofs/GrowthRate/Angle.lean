module
public import Proofs.GrowthGap.Combine
public import Proofs.Arc.Length

/-! A smooth periodic angle with a flat zero around every integer and arbitrarily small loss of mean slope. -/
@[expose] public noncomputable section
namespace Tangential.GrowthRate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap

def angle (n : ℕ) : Line := fun t => π/2*ramp (rate n) (sin (π*t)^2)
def speed (l : ℝ) (θ : Line) : Line := fun t => l*sin (θ t)

structure Profile (ν l : ℝ) (θ : Line) : Prop where
  smooth : ContDiff ℝ ∞ θ
  periodic : Function.Periodic θ 1
  vanishes : ∃ r > 0, ∀ t, |t| ≤ r → θ t = 0
  pos : ∀ t, 0 ≤ speed l θ t
  avg : ν < Arc.length (speed l θ) 1

lemma angle_reg (n : ℕ) : ContDiff ℝ ∞ (angle n) :=
  contDiff_const.mul ((ramp_reg _).comp (((contDiff_const.mul contDiff_id).sin).pow 2))

lemma angle_period (n : ℕ) : Function.Periodic (angle n) 1 := by
  intro t
  simp only [angle,mul_add,mul_one,sin_add_pi,neg_sq]

lemma angle_zero (n : ℕ) : ∃ r > 0, ∀ t, |t| ≤ r → angle n t = 0 := by
  have h : Continuous (fun t : ℝ => sin (π*t)^2) := by fun_prop
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), sin (π*t)^2 ≤ rate n/4 :=
    h.continuousAt.eventually (ge_mem_nhds (by simpa using rate_pos n))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r/2,half_pos hr,fun t h => ?_⟩
  have he : sin (π*t)^2 ≤ rate n/4 := hb (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith)
  rw [angle,ramp_left (rate_pos n) he,mul_zero]

lemma speed_mean (l : ℝ) :
    Tendsto (fun n => Arc.length (speed l (angle n)) 1) atTop (𝓝 l) := by
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ∀ᶠ n in atTop, speed l (angle n) t = l := by
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
      (mul_lt_of_lt_one_right pi_pos ht.2)
    have hk : Tendsto (fun n => 3*rate n/4) atTop (𝓝 0) := by
      simpa using (rate_lim.const_mul 3).div_const 4
    filter_upwards [hk.eventually (ge_mem_nhds (sq_pos_of_pos hs))] with n hn
    rw [speed,angle,ramp_right (rate_pos n) hn,mul_one,sin_pi_div_two,mul_one]
  have hl : (∫ _ in Ioo (0:ℝ) 1, l) = l := by simp
  simp only [Arc.length,intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  conv_rhs => rw [← hl]
  refine tendsto_integral_of_dominated_convergence (fun _ => |l|) (fun n =>
    (continuous_const.mul (angle_reg n).sin.continuous).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun t => ?_) ?_
  · rw [Real.norm_eq_abs,speed,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact tendsto_const_nhds.congr' ((he t ht).mono fun _ h => h.symm)

theorem profile {ν l : ℝ} (hl : 0 < l) (hν : ν < l) : ∃ θ, Profile ν l θ := by
  obtain ⟨n,hn⟩ := ((speed_mean l).eventually (lt_mem_nhds hν)).exists
  refine ⟨_,angle_reg n,angle_period n,angle_zero n,fun t => ?_,hn⟩
  apply mul_nonneg hl.le
  have h : 0 ≤ ramp (rate n) (sin (π*t)^2) := smoothTransition.nonneg _
  have k : ramp (rate n) (sin (π*t)^2) ≤ 1 := smoothTransition.le_one _
  exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) h)
    ((mul_le_of_le_one_right (by positivity) k).trans (by linarith [pi_pos]))

end Tangential.GrowthRate

