module
public import Proofs.Kernel.Energy

/-! L¹ control of a trace by the function and a single partial derivative. -/
@[expose] public noncomputable section
namespace Tangential.StripTrace
open MeasureTheory Set Filter
open scoped ContDiff
variable {t : Option ℝ} {f g : Line} {a b r : ℝ}

def length : Option ℝ → ℝ
  | none => 1
  | some T => T

lemma line (hd : ∀ z, HasDerivAt f (g z) z) (hf : IntegrableOn f (spanZ t))
    (hg : IntegrableOn g (spanZ t)) (hr : 0 < r) (hs : Ioc 0 r ≤ᵐ[volume] spanZ t)
    (ha : ∀ y ∈ Ioc 0 r, uIoc y a ≤ᵐ[volume] spanZ t) :
    |f a| ≤ r⁻¹ * (∫ z in spanZ t, |f z|) + ∫ z in spanZ t, |g z| := by
  let B := ∫ z in spanZ t, |g z|
  have he (y : ℝ) (hy : y ∈ Ioc 0 r) : |f a| - B ≤ |f y| := by
    have hi : IntervalIntegrable g volume y a :=
      intervalIntegrable_iff.mpr (hg.mono_set_ae (ha y hy))
    have hn := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f := g) (μ := volume) (a := y) (b := a)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hi] at hn
    simp only [Real.norm_eq_abs] at hn
    have hm : |f a-f y| ≤ B := hn.trans
      (setIntegral_mono_set hg.abs (Eventually.of_forall fun _ => abs_nonneg _) (ha y hy))
    linarith only [hm,abs_sub_abs_le_abs_sub (f a) (f y)]
  have hu := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    ((hf.mono_set_ae hs).abs) measurableSet_Ioc he
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hr.le,sub_zero] at hu
  rw [← sub_le_iff_le_add,le_inv_mul_iff₀ hr]
  exact hu.trans (setIntegral_mono_set hf.abs (Eventually.of_forall fun _ => abs_nonneg _) hs)

lemma point (hd : ∀ z, HasDerivAt f (g z) z) (hf : IntegrableOn f (spanZ t))
    (hg : IntegrableOn g (spanZ t))
    (hp : ∀ T, t = some T → 0 < T ∧ Function.Periodic f T) (z : ℝ) :
    |f z| ≤ (length t)⁻¹ * (∫ z in spanZ t, |f z|) + ∫ z in spanZ t, |g z| := by
  cases t with
  | none =>
    exact line (t := none) hd hf hg (r := 1) one_pos (Eventually.of_forall fun _ _ => trivial)
      (fun _ _ => Eventually.of_forall fun _ _ => trivial)
  | some T =>
    obtain ⟨ht,hp⟩ := hp T rfl
    obtain ⟨a,ha,hz⟩ := hp.exists_mem_Ico ht z 0
    rw [zero_add] at ha
    rw [hz]
    have hh : Ioc 0 T ≤ᵐ[volume] Ioo 0 T := by
      filter_upwards [show Ioo 0 T =ᵐ[volume] Ioc 0 T from Ioo_ae_eq_Ioc] with x hx
      exact hx.mpr
    refine line (t := some T) hd hf hg ht hh (fun y hy => ?_)
    change uIoc y a ≤ᵐ[volume] Ioo 0 T
    filter_upwards [hh] with s hss hs
    apply hss
    rcases le_total y a with h|h
    · rw [uIoc_of_le h] at hs
      exact ⟨hy.1.trans hs.1,hs.2.trans ha.2.le⟩
    rw [uIoc_of_ge h] at hs
    exact ⟨ha.1.trans_lt hs.1,hs.2.trans hy.2⟩

end Tangential.StripTrace

