module
public import Proofs.LevelPower.Sequence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Averaging a moving observation window over the arclength circle. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {h T y e : ℝ} {f : Line}

def box (h T : ℝ) (f : Line) (y : ℝ) := ∫ z in Icc (-T) T, f (y+h*z)

lemma box_continuous (hf : Continuous f) : Continuous (box h T f) :=
  continuous_parametric_integral_of_continuous (f := fun y z : ℝ => f (y+h*z))
    (hf.comp (continuous_fst.add (continuous_const.mul continuous_snd))) isCompact_Icc

lemma box_nonneg (hf : ∀ y, 0 ≤ f y) : 0 ≤ box h T f y :=
  setIntegral_nonneg measurableSet_Icc (fun _ _ => hf _)

lemma average (he : 0 < e) (ht : 0 ≤ T)
    (hf : Continuous f) (hp : Function.Periodic f e) :
    ∫ y in Ico 0 e, box h T f y = 2*T * ∫ y in Ico 0 e, f y := by
  let G : Pt → ℝ := fun p => f (p.1+h*p.2)
  have hc : Continuous G := hf.comp (continuous_fst.add (continuous_const.mul continuous_snd))
  have hi : Integrable G ((volume.restrict (Ico 0 e)).prod (volume.restrict (Icc (-T) T))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self (Subset.refl _))
  have hq (z : ℝ) : ∫ y in Ico 0 e, f (y+h*z) = ∫ y in Ico 0 e, f y := by
    rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le he.le,← intervalIntegral.integral_of_le he.le,
      intervalIntegral.integral_comp_add_right,zero_add,add_comm e]
    simpa using hp.intervalIntegral_add_eq (h*z) 0
  unfold box
  rw [integral_integral_swap (f := fun y z => f (y+h*z)) hi]
  simp_rw [hq]
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -T ≤ T),smul_eq_mul]
  ring

end Tangential.PowerSelect
