module
public import Proofs.GrowingExclude.Data

/-! A nonzero periodic field cannot obey the one-sided exponential window estimate. -/
@[expose] public noncomputable section
namespace Tangential.GrowingExclude
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingWeak GrowingODE GrowthWeight GrowthGap GrowthRate

variable {F : Field} {T ν : ℝ} {m : Line}

lemma cost_eq (m : Line) (t : ℝ) : cost m t = ∫ z in t-1..t+1, m z^2 := by
  rw [intervalIntegral.integral_of_le (by linarith),cost,GrowingODE.window,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma recur_cost (hp : Function.Periodic m T) (t : ℝ) (n : ℕ) :
    cost m (t-n*T) = cost m t := by
  rw [cost_eq,cost_eq,show t-(n:ℝ)*T-1 = t-1-n*T by ring,
    show t-(n:ℝ)*T+1 = t+1-n*T by ring,
    ← intervalIntegral.integral_comp_sub_right (fun z => m z^2)]
  have he (z : ℝ) : m (z-n*T) = m z := by
    simpa using hp.sub_int_mul_eq (x:=z) (n:ℤ)
  simp only [he]

lemma impossible (hp : Function.Periodic m T) (hT : 0 < T) (hν : 0 < ν)
    (hm : Continuous m) {C : ℝ} (hb : ∀ t, cost m t ≤ (C*exp (ν*t))^2) : m = 0 := by
  ext t
  have ht : Tendsto (fun n : ℕ => (C*exp (ν*t)*exp ((-ν*T)*n))^2) atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) hT))).const_mul (C*exp (ν*t))).pow 2
  have hx : cost m t ≤ 0 := by
    refine ge_of_tendsto' ht (fun n => ?_)
    rw [mul_assoc,← exp_add,show ν*t + -ν*T*n = ν*(t-n*T) by ring,← recur_cost hp t n]
    exact hb _
  by_contra hn
  have hi := intervalIntegral.integral_pos (show t-1 < t+1 by linarith)
    (hm.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨t,⟨by linarith,by linarith⟩,sq_pos_of_ne_zero hn⟩
  rw [cost_eq] at hx
  exact hx.not_gt hi

lemma periodic (hp : Period F T) (hT : 0 < T) (hν : 0 < ν) (hf : Transverse.Regular F)
    (hc : Controlled F (fun t => ν*t)) : F = 0 := by
  have ht : Function.Periodic (size F) T := by
    intro t
    have he (s : ℝ) : F (s,t+T) = F (s,t) := congrFun hp (s,t)
    simp only [size,sectionSq,sectionInt,Pi.mul_apply,he]
  obtain ⟨C,_,hb⟩ := hc
  refine size_zero hf (impossible ht hT hν (size_cont hf) (C:=C) (fun t => ?_))
  rw [size_window hf.val]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (hb t) 2

end Tangential.GrowingExclude

