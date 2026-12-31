module
public import Proofs.Fourier.Angle

/-! Orthogonality over one period, with the constant mode normalized separately. -/
public noncomputable section
namespace Tangential.Angle
open MeasureTheory Set
variable {T : ℝ} (ht : 0 < T) (i j : ℤ)

lemma localL2 {p : Line} (hc : Continuous p) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (((hc.pow 2).continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := T))).mono_set
      Ioo_subset_Icc_self)

lemma localL1 {p : Line} (hc : Continuous p) : IntegrableOn p (Ioo 0 T) :=
  (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma sub_freq : freq T (i-j) = freq T i - freq T j := by simp [freq]; ring
lemma add_freq : freq T (i+j) = freq T i + freq T j := by simp [freq]; ring

include ht
lemma cc : (∫ x in Ioo 0 T, c T i x * c T j x) =
    ((if i-j = 0 then T else 0) + if i+j = 0 then T else 0)/2 := by
  have he : ∀ x, c T i x * c T j x = (c T (i-j) x + c T (i+j) x)/2 := by
    intro x
    simp only [c,sub_freq,add_freq,sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  simp_rw [he]
  rw [integral_div,integral_add (localL1 (c_smooth _).continuous)
    (localL1 (c_smooth _).continuous),mean_c ht,mean_c ht]

lemma ss : (∫ x in Ioo 0 T, s T i x * s T j x) =
    ((if i-j = 0 then T else 0) - if i+j = 0 then T else 0)/2 := by
  have he : ∀ x, s T i x * s T j x = (c T (i-j) x - c T (i+j) x)/2 := by
    intro x
    simp only [s,c,sub_freq,add_freq,sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  simp_rw [he]
  rw [integral_div,integral_sub (localL1 (c_smooth _).continuous)
    (localL1 (c_smooth _).continuous),mean_c ht,mean_c ht]

lemma sc : (∫ x in Ioo 0 T, s T i x * c T j x) = 0 := by
  have he : ∀ x, s T i x * c T j x = (s T (i-j) x + s T (i+j) x)/2 := by
    intro x
    simp only [s,sub_freq,add_freq,sub_mul,add_mul,Real.sin_sub,Real.sin_add,c]
    ring
  simp_rw [he]
  rw [integral_div,integral_add (localL1 (s_smooth _).continuous)
    (localL1 (s_smooth _).continuous),mean_s ht,mean_s ht]
  norm_num

lemma off (hne : i ≠ j) : (∫ x in Ioo 0 T, raw T i x * raw T j x) = 0 := by
  unfold raw
  split <;> split
  · rw [cc ht,ite_eq_right (by omega),ite_eq_right (by omega)]
    norm_num
  · simpa only [mul_comm] using sc ht j i
  · exact sc ht i j
  · rw [ss ht,ite_eq_right (by omega),ite_eq_right (by omega)]
    norm_num

lemma diag : (∫ x in Ioo 0 T, raw T i x * raw T i x) = (scale T i)^2 := by
  rw [scale,Real.sq_sqrt (by split <;> positivity)]
  unfold raw
  split
  · rw [cc ht,ite_eq_left (by omega)]
    split <;> split <;> first | omega | ring
  · rw [ss ht,ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]

theorem inner : (∫ x in Ioo 0 T, q T i x * q T j x) = if i = j then 1 else 0 := by
  simp only [q,div_mul_div_comm,integral_div]
  split
  next h =>
    subst j
    rw [diag ht,← sq,div_self (pow_ne_zero _ (positive ht i).ne')]
  next h => rw [off ht i j h,zero_div]

lemma l2 : MemLp (q T j) 2 (volume.restrict (Ioo 0 T)) := localL2 (test ht j).1.continuous

end Tangential.Angle

