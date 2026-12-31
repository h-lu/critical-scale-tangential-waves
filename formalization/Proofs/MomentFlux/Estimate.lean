module
public import Proofs.MomentSize.Panels

/-! Control of a scalar periodic function by its mean and the total variation over a period. -/
@[expose] public noncomputable section
namespace Tangential.MomentFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize TubeMoment
open scoped RealInnerProductSpace

variable {h T t s C : ℝ} {m l d p q r : Line} {M L D : ℕ → Line} {Y : ℕ → ℝ}


lemma change_le (hp : Scalar T p) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    |p t - p s| ≤ amount T (deriv p) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=t)
    (fun z _ => (hp.smooth.differentiable (by simp) z).hasDerivAt)
    (hp.der.smooth.continuous.intervalIntegrable _ _)
  rw [← he,intervalIntegral.integral_of_le hst,← integral_Ico_eq_integral_Ioc]
  exact (abs_integral_le_integral_abs ..).trans
    (setIntegral_mono_set (integrate hp.der).abs (Eventually.of_forall fun z => abs_nonneg _)
      (Eventually.of_forall (Ico_subset_Ico hs.1 ht.2)))

lemma difference (hp : Scalar T p) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |p t - p s| ≤ amount T (deriv p) := by
  rcases le_total s t with h|h
  · exact change_le hp hs ht h
  rw [abs_sub_comm]
  exact change_le hp ht hs h

lemma integral_bound (hp : Scalar T p) (hT : 0 < T) (h : ∀ y ∈ Icc 0 T, |p y| ≤ C) :
    amount T p ≤ T * C := by
  have hi : IntegrableOn (fun _ : ℝ => C) (Ico 0 T) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have he := setIntegral_mono_on (integrate hp).abs hi measurableSet_Ico
    (fun y hy => h y (Ico_subset_Icc_self hy))
  simpa only [amount,setIntegral_const,Real.volume_real_Ico_of_le hT.le,sub_zero,smul_eq_mul] using! he

lemma bound (hT : 0 < T) (hp : Scalar T p) (ht : t ∈ Icc 0 T) :
    |p t| ≤ amount T (deriv p) + |∫ y in Ico 0 T, p y| / T := by
  have hc : Scalar T (fun _ => p t) := ⟨contDiff_const,fun _ => rfl⟩
  have he := (abs_integral_le_integral_abs ..).trans
    (integral_bound (hc.sub hp) hT (fun _ hy => difference hp hy ht))
  simp only [Pi.sub_apply] at he
  rw [integral_sub (integrate hc) (integrate hp),setIntegral_const,
    Real.volume_real_Ico_of_le hT.le,sub_zero,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hT
  have hw : |T*p t| = T*|p t| := by rw [abs_mul,abs_of_pos hT]
  rw [mul_add,mul_div_cancel₀ _ hT.ne',← hw]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he))

end Tangential.MomentFlux
