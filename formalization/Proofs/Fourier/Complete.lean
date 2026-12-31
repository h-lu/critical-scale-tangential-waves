module
public import Proofs.Fourier.Orthogonal

/-! Completeness of the real angular family from Parseval on AddCircle. -/
public noncomputable section
namespace Tangential.Angle
open MeasureTheory Set
variable {T : ℝ} {f : Line} (ht : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ j, (∫ x in Ioo 0 T, f x * q T j x) = 0)

include ht h
lemma raw_vanish (j : ℤ) : (∫ x in Ioo 0 T, f x * raw T j x) = 0 := by
  have he := h j
  simp only [q,← mul_div_assoc,integral_div] at he
  exact (div_eq_zero_iff.mp he).resolve_right (positive ht j).ne'

lemma c_vanish (j : ℤ) : (∫ x in Ioo 0 T, f x * c T j x) = 0 := by
  by_cases hj : 0 ≤ j
  · simpa only [raw,ite_eq_left hj] using raw_vanish ht h j
  have he : raw T (-j) = c T j := by
    rw [raw,ite_eq_left (by omega)]
    ext x
    simp [c,freq,neg_div]
  rw [← he,raw_vanish ht h]

lemma s_vanish (j : ℤ) : (∫ x in Ioo 0 T, f x * s T j x) = 0 := by
  rcases lt_trichotomy j 0 with hj|hj|hj
  · simpa only [raw,ite_eq_right hj.not_ge] using raw_vanish ht h j
  · simp [hj,s,freq]
  · have he : raw T (-j) = -s T j := by
      rw [raw,ite_eq_right (by omega)]
      ext x
      simp [s,freq,neg_div]
    simpa only [he,Pi.neg_apply,mul_neg,integral_neg,neg_eq_zero] using raw_vanish ht h (-j)

omit ht h in
lemma kernel (T x : ℝ) (j : ℤ) :
    fourier j (x : AddCircle (T-0)) = (c T j x : ℂ) + s T j x * Complex.I := by
  rw [fourier_coe_apply]
  change _ = (Real.cos (freq T j * x) : ℂ) + Real.sin (freq T j * x) * Complex.I
  rw [← Complex.exp_ofReal_mul_I]
  congr 1
  simp only [freq,tau,sub_zero,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  ring

include hf
lemma complex_vanish (j : ℤ) : fourierCoeffOn ht (fun x => (f x : ℂ)) j = 0 := by
  rw [fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le ht.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have he : ∀ x : ℝ, fourier (-j) (x : AddCircle (T-0)) • (f x : ℂ) =
      ((f x * c T (-j) x : ℝ) : ℂ) + (f x * s T (-j) x : ℝ) * Complex.I := by
    intro x
    rw [kernel,smul_eq_mul]
    push_cast
    ring
  simp_rw [he]
  have hc := hf.integrable_mul (localL2 (c_smooth (T := T) (-j)).continuous)
  have hs := hf.integrable_mul (localL2 (s_smooth (T := T) (-j)).continuous)
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _),integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,c_vanish ht h,s_vanish ht h]
  simp

theorem complete : f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hi : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc 0 T)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf.ofReal
  have h0 := tsum_sq_fourierCoeffOn ht hi
  rw [intervalIntegral.integral_of_le ht.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
  simp only [complex_vanish ht hf h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,tsum_zero,sub_zero,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h0
  have hz := (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero ht.ne')
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
    hf.integrable_sq).mp hz] with x hx
  exact sq_eq_zero_iff.mp hx

end Tangential.Angle

