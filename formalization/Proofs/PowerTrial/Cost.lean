module
public import Proofs.PowerTrial.Transition

/-! Summation of the two weighted derivative costs, retaining the mass on a fixed middle interval. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Ends Deformation MovingTest GrowingFlux PowerForm

variable {q p : Line} {l r e w z x y K B ε : ℝ} {I : Set ℝ}

lemma cap_gradient (h : Profile q) (hK : 0 < K)
    (hk : ∀ e > 0, ∀ z, |deriv (ramp e) z| ≤ K/e)
    (hl : Transition q K ε l e) (hr : Transition q K ε r w) (hm : l+e ≤ r-w) :
    (∫ z, gradient (cap l r e w) q z) ≤ ε+ε := by
  obtain ⟨he,B,_,hb,h₁⟩ := hl
  obtain ⟨hw,C,_,hc,h₂⟩ := hr
  let u := (Icc l (l+e)).indicator (fun _ => (K/e*B)^2)
  let v := (Icc (r-w) r).indicator (fun _ => (K/w*C)^2)
  have hi : Integrable u := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_ne_top)
  have hj : Integrable v := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_ne_top)
  have h₃ : (∫ z, u z) ≤ ε := by
    unfold u
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,add_sub_cancel_left]
    exact h₁
  have h₄ : (∫ z, v z) ≤ ε := by
    unfold v
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,sub_sub_cancel]
    exact h₂
  refine (integral_mono (gradient_int (cap_compact ⟨he,hw,hm⟩) h) (hi.add hj) ?_).trans ?_
  · intro z
    rw [gradient,cap_der,Pi.add_apply]
    have hu : 0 ≤ u z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hv : 0 ≤ v z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases hz : z ∈ Icc l (l+e)
    · rw [rampD_off hw (Or.inr (show w ≤ r-z by linarith only [hz.2,hm])),sub_zero]
      refine le_add_of_le_of_nonneg ?_ hv
      unfold u
      rw [indicator_of_mem hz]
      exact ramp_est he hK hk (hb _ (by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith only [hz.2]))
    rw [rampD_off he (y:=z-l) (by simp only [mem_Icc] at hz; grind),zero_sub,neg_mul,neg_sq]
    by_cases ht : z ∈ Icc (r-w) r
    · refine le_add_of_nonneg_of_le hu ?_
      unfold v
      rw [indicator_of_mem ht]
      exact ramp_est hw hK hk (hc _ (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith only [ht.1]))
    rw [rampD_off hw (y:=r-z) (by simp only [mem_Icc] at ht; grind),zero_mul,zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg hu hv
  rw [integral_add' hi hj]
  exact add_le_add h₃ h₄

lemma retained (h : Profile q) (hw : Width l r e w) (hl : l+e ≤ x) (hr : y ≤ r-w) :
    (∫ z in Icc x y, q z ^ 2) ≤ ∫ z, ((cap l r e w * q) z)^2 := by
  have hi := LiftGap.line_sq_int ((cap_compact hw).1.continuous.mul h.smooth.continuous)
    (cap_compact hw).2.mul_right
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s:=Icc x y) hi
    (Eventually.of_forall fun _ => sq_nonneg _))
  exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
    rw [Pi.mul_apply,cap_one hw ⟨hl.trans hz.1,hz.2.trans hr⟩,one_mul]

end Tangential.PowerTrial
