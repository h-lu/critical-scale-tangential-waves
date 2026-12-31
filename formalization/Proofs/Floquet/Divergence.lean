module
public import Proofs.Floquet.Confined

/-! The divergence theorem for a periodic L¹ current on the cylinder.
Only its total divergence has to be integrable at infinity. -/
public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {T : ℝ} {X Y D E : Field} {p q : Line}

lemma div_test (hx : Partial (1,0) X D) (hy : Partial (0,1) Y E)
    (ax : Allowed (some T) X) (ay : Allowed (some T) Y) (ad : Allowed (some T) (D+E))
    (hp : compactLine p) (hq : testZ (some T) q) :
    (∫ x in slab T, (D+E) x*tensor p q x) =
      -(∫ x in slab T, X x * tensor (deriv p) q x) -
        ∫ x in slab T, Y x * tensor p (deriv q) x := by
  have hw := wrap_compact hq ax
  have ht := tensor_test hp hw
  have h1 := (partial_iff hx.locallyIntegrableOn hx.locallyIntegrableOn_deriv).mp hx _ ht
  have h2 := (partial_iff hy.locallyIntegrableOn hy.locallyIntegrableOn_deriv).mp hy _ ht
  simp_rw [← dx_eq (ht.1.differentiable (by simp) _),dx_tensor] at h1
  simp_rw [← dy_eq (ht.1.differentiable (by simp) _),dy_tensor] at h2
  rw [tensor_wrap hx.locallyIntegrableOn ax hp.der hq] at h1
  rw [tensor_wrap_der hy.locallyIntegrableOn ay hp hq] at h2
  have hi := hx.locallyIntegrableOn_deriv.add hy.locallyIntegrableOn_deriv
  change (∫ x in region (some T), (D+E) x*tensor p q x) = _
  rw [← tensor_wrap hi ad hp hq]
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (tensor_integrable hx.locallyIntegrableOn_deriv hp hw)
    (tensor_integrable hy.locallyIntegrableOn_deriv hp hw),h1,h2,sub_eq_add_neg]
  rfl

lemma div_zero (hx : Partial (1,0) X D) (hy : Partial (0,1) Y E) (ht : 0 < T)
    (ax : Period X T) (ay : Period Y T) (ad : Period (D+E) T)
    (ix : IntegrableOn X (slab T)) (iy : IntegrableOn Y (slab T))
    (id : IntegrableOn (D+E) (slab T)) : (∫ x in slab T, (D+E) x) = 0 := by
  have h1 := tensor_limit (t:=some T) id cutoff_lim (cutoffZ_lim (some T))
  have h2 := (tensor_limit (t:=some T) ix cutoff_der_lim (cutoffZ_lim (some T))).neg.sub
    (tensor_limit (t:=some T) iy cutoff_lim (cutoffZ_der_lim (some T)))
  have he := tendsto_nhds_unique (h1.congr (fun n =>
    div_test hx hy ⟨ht,ax⟩ ⟨ht,ay⟩ ⟨ht,ad⟩ (cutoff_compact n) (cutoffZ_test _ n))) h2
  simpa only [region,mul_zero,zero_mul,neg_zero,sub_zero,mul_one] using he

variable {u v : CField} {β : ℝ}

lemma loc (ht : 0 < T) (hp : Twisted T β v) (hi : CL2 T v) {f : Field}
    (hm : LocallyIntegrableOn f univ) (hb : ∀ x, |f x| ≤ ‖v x‖) : localL2 f := by
  have hh := (dot_period hp hp).locallyIntegrable ht (dot_int hi hi)
  intro K hK
  have hA := (locallyIntegrableOn_univ.mp hm).aestronglyMeasurable.restrict (s:=K)
  refine (memLp_two_iff_integrable_sq hA).mpr ((hh.integrableOn_isCompact hK).mono' (hA.pow 2) ?_)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),dot_sq]
  exact sq_le_sq.mpr ((hb x).trans (le_abs_self _))

lemma div_mul {e : Pt} {u' v' : CField}
    (ht : 0 < T) (hp : Twisted T β u) (hp' : Twisted T β u') (hi : CL2 T u) (hi' : CL2 T u')
    (hr : Partial e (Complex.re ∘ u) (Complex.re ∘ u'))
    (hj : Partial e (Complex.im ∘ u) (Complex.im ∘ u'))
    (hc : Continuous v) (hc' : Continuous v')
    (kr : Partial e (Complex.re ∘ v) (Complex.re ∘ v'))
    (kj : Partial e (Complex.im ∘ v) (Complex.im ∘ v')) :
    Partial e (dot u v) (dot u' v + dot u v') := by
  have h {f : Field} (hf : Continuous f) : localL2 f :=
    fun K hk => (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ((hf.pow 2).continuousOn.integrableOn_compact hk)
  have h1 := partial_mul hr kr
    (loc ht hp hi hr.locallyIntegrableOn fun _ => Complex.abs_re_le_norm _)
    (loc ht hp' hi' hr.locallyIntegrableOn_deriv fun _ => Complex.abs_re_le_norm _)
    (h (Complex.continuous_re.comp hc)) (h (Complex.continuous_re.comp hc'))
  have h2 := partial_mul hj kj
    (loc ht hp hi hj.locallyIntegrableOn fun _ => Complex.abs_im_le_norm _)
    (loc ht hp' hi' hj.locallyIntegrableOn_deriv fun _ => Complex.abs_im_le_norm _)
    (h (Complex.continuous_im.comp hc)) (h (Complex.continuous_im.comp hc'))
  unfold dot
  rw [add_add_add_comm (Complex.re ∘ u' * (Complex.re ∘ v))]
  exact h1.add h2

end Tangential.Floquet
