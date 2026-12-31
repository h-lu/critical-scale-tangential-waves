module
public import Proofs.Limit.Belt

/-! Convergence against all compact tests in the covering plane. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
variable {f g : Field} {F : ℕ → Field} {T : ℝ}

lemma integral_cs {μ : Measure Pt} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ| ≤ Real.sqrt (∫ x, f x^2 ∂μ) * Real.sqrt (∫ x, g x^2 ∂μ) := by
  have eq {u v : Field} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      ⟪hu.toLp u,hv.toLp v⟫ = ∫ x, u x*v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy]
  simp only [sq]
  rw [← eq hf hf,← eq hg hg,← eq hf hg,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm (hf.toLp _) (hg.toLp _)

lemma InMass.test (h : InMass (some T) F f) (ht : 0 < T)
    (hp : ∀ n, Period (F n) T) (hp' : Period f T)
    (hc : ∀ n, Continuous (F n)) (hc' : Continuous f)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, F n x * g x) atTop (𝓝 (∫ x, f x * g x)) := by
  obtain ⟨R,hR⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt (R/T)
  rw [div_lt_iff₀ ht] at hk
  let S := belt (-(k*T)) (k*T)
  have hg2 : MemLp g 2 (volume.restrict S) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hg.pow 2).integrable_of_hasCompactSupport (by simp only [sq]; exact hs.mul_left)).integrableOn
  have hz (x : Pt) (hx : x ∉ S) : g x = 0 := by
    by_contra! h
    have hh := hR x (subset_tsupport g h)
    rw [Real.norm_eq_abs] at hh
    have h1 := abs_lt.mp (hh.trans_lt hk)
    exact hx ⟨h1.1,h1.2.le⟩
  have he (n : ℕ) : |(∫ x, F n x * g x) - ∫ x, f x * g x| ≤
      Real.sqrt (2*k) * massNorm (some T) (F n-f) * l2Norm S g := by
    have ha : Allowed (some T) (F n-f) := Allowed.sub ⟨ht,hp n⟩ ⟨ht,hp'⟩
    obtain ⟨hi,hj⟩ := ha.2.sq_belt ht ((h.l2 n).sub h.last) ((hc n).sub hc') k
    have h1 := integral_cs hi hg2
    rw [hj,Real.sqrt_mul (by positivity),Real.sqrt_sq (massNorm_nonneg _ _)] at h1
    rw [← integral_sub (int_product_test (hc n) hg hs) (int_product_test hc' hg hs)]
    simp only [Pi.sub_apply,sub_mul] at h1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (fun x hx => by rw [hz x hx]; ring)]
    exact h1
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  apply squeeze_zero (fun _ => abs_nonneg _) he
  simpa only [mul_zero,zero_mul] using (h.diff.const_mul (Real.sqrt (2*k))).mul_const (l2Norm S g)

end Tangential

