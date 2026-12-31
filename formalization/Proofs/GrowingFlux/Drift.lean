module
public import Proofs.GrowingFlux.Size

/-! A moving-window estimate excluding a nonzero constant drift under one-sided decay. -/
@[expose] public noncomputable section
namespace Tangential.GrowingFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth
open GrowingODE

variable {p r : Line} {C B M t ν : ℝ}

lemma drift_bound (hp : ContDiff ℝ ∞ p) (hr : Continuous r)
    (hB : 0 < B) (hM : 0 < M) (hb : cost r t ≤ M^2)
    (ha : ∀ z, |p z| ≤ B * |r z|) (hd : ∀ z, |deriv p z - C| ≤ B * |r z|) :
    |C| ≤ 6 * B * M := by
  obtain ⟨x,hx,hs⟩ := find_small hr hM hb (x:=t-1) (y:=t-1/2) le_rfl (by linarith) (by ring)
  obtain ⟨y,hy,ht⟩ := find_small hr hM hb (x:=t+1/2) (y:=t+1) (by linarith) le_rfl (by ring)
  have hw : 1 ≤ y-x := by linarith only [hx.2,hy.1]
  have hxy : x ≤ y := by linarith only [hw]
  have hf : Continuous (fun z => deriv p z - C) :=
    (hp.continuous_deriv (by simp)).sub continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun z => p z - C*z) (f':=fun z => deriv p z - C)
    (fun z _ => by simpa using! ((hp.differentiable (by simp) z).hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul C))) (hf.intervalIntegrable x y)
  have hj : |p y - C*y - (p x - C*x)| ≤ B*(2*M) := by
    rw [← he,intervalIntegral.integral_of_le hxy]
    have hm : (∫ z in Ioc x y, |deriv p z - C|) ≤ ∫ z in Ioc x y, B * |r z| :=
      integral_mono ((hf.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self)
        (((continuous_const.mul hr.abs).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self) hd
    rw [integral_const_mul] at hm
    have hh : (∫ z in Ioc x y, |r z|) ≤ ∫ z in GrowingODE.window t, |r z| :=
      setIntegral_mono_set (hr.abs.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)))
    exact (abs_integral_le_integral_abs ..).trans (hm.trans
      (mul_le_mul_of_nonneg_left (hh.trans (abs_cost hr hM hb)) hB.le))
  have h1 := (ha x).trans (mul_le_mul_of_nonneg_left hs hB.le)
  have h2 := (ha y).trans (mul_le_mul_of_nonneg_left ht hB.le)
  refine (le_mul_of_one_le_right (abs_nonneg C) hw).trans ?_
  rw [← abs_of_nonneg (zero_le_one.trans hw),← abs_mul]
  simp only [abs_le] at h1 h2 hj ⊢
  constructor <;> linarith only [h1,h2,hj]

lemma no_drift (hp : ContDiff ℝ ∞ p) (hr : Continuous r) (hB : 0 < B)
    (ha : ∀ z, |p z| ≤ B * |r z|) (hd : ∀ z, |deriv p z - C| ≤ B * |r z|)
    (hν : 0 < ν) (hw : ∃ A > 0, ∀ t, cost r t ≤ (A*exp (ν*t))^2) : C = 0 := by
  obtain ⟨A,hA,hw⟩ := hw
  have he : Tendsto (fun t => 6*B*(A*exp (ν*t))) atBot (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hν)
    simpa using! (ht.const_mul A).const_mul (6*B)
  exact abs_nonpos_iff.mp (ge_of_tendsto he
    (Eventually.of_forall fun t => drift_bound hp hr hB (by positivity) (hw t) ha hd))

end Tangential.GrowingFlux

