module
public import Proofs.Weak.Wrap

/-! Compact x periodic tests and weak identities on one fundamental region. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

def tensor (p q : Line) : Field := fun x => p x.1 * q x.2
variable {p q w : Line} {T : ℝ} {t : Option ℝ} {f g : Field} {e : Pt}

lemma compactLine.der (hp : compactLine p) : compactLine (deriv p) :=
  ⟨(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (∞+1) p by simpa using hp.1)).2.2,hp.2.deriv⟩

lemma tensor_test (hp : compactLine p) (hq : compactLine q) :
    testOn univ (tensor p q) := by
  refine ⟨(hp.1.comp contDiff_fst).mul (hq.1.comp contDiff_snd),?_,subset_univ _⟩
  apply HasCompactSupport.of_support_subset_isCompact (hp.2.prod hq.2)
  intro x hx
  have h := mul_ne_zero_iff.mp (show p x.1 * q x.2 ≠ 0 from hx)
  exact ⟨subset_tsupport _ h.1,subset_tsupport _ h.2⟩

lemma dx_tensor (p q : Line) : dx (tensor p q) = tensor (deriv p) q := by
  funext x
  exact deriv_mul_const_field (u := p) (q x.2)
lemma dy_tensor (p q : Line) : dy (tensor p q) = tensor p (deriv q) := by
  funext x
  exact deriv_const_mul_field (v := q) (p x.1)

lemma tensor_integrable (hf : LocallyIntegrableOn f univ)
    (hp : compactLine p) (hq : compactLine q) :
    Integrable (fun x => f x * tensor p q x) := by
  have h := tensor_test hp hq
  exact (locallyIntegrableOn_univ.mp hf).integrable_smul_right_of_hasCompactSupport
    h.1.continuous h.2.1

lemma fold_integral (ht : 0 < T) (hf : Integrable f)
    (hz : ∀ x, x.2 ∉ Ioc (-T) T → f x = 0)
    (hs : ∀ x ∈ slab T, f (x.1,x.2-T) + f x = g x) :
    ∫ x, f x = ∫ x in slab T, g x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := belt (-T) T) hz,
    ← belt_union (neg_nonpos.mpr ht.le) ht.le,
    setIntegral_union (belt_disjoint _ _ _) (belt_meas _ _) hf.integrableOn hf.integrableOn]
  have hu := belt_integral f (-T) 0 (-T)
  rw [sub_self,zero_sub,neg_neg] at hu
  have hi := (belt_integrable f (-T) 0 (-T)).mpr hf.integrableOn
  rw [sub_self,zero_sub,neg_neg] at hi
  rw [← hu,← integral_add hi hf.integrableOn,belt_open]
  apply setIntegral_congr_fun (region_meas (some T))
  intro x hx
  exact hs x hx

lemma tensor_fold (ht : 0 < T) (hf : LocallyIntegrableOn f univ) (ha : Period f T)
    (hp : compactLine p) (hq : compactLine q) (hw : folds T q w) :
    ∫ x, f x * tensor p q x = ∫ x in slab T, f x * tensor p w x := by
  apply fold_integral ht (tensor_integrable hf hp hq)
  · intro x hx
    simp only [tensor,hw.1 _ hx,mul_zero]
  intro x hx
  have he : f (x.1,x.2-T) = f x := (ha.fiber x.1).sub_eq x.2
  simp only [tensor,he,← mul_add,hw.2 x.2 hx]

lemma tensor_wrap (hf : LocallyIntegrableOn f univ) (ha : Allowed t f)
    (hp : compactLine p) (hq : testZ t q) :
    ∫ x, f x * tensor p (wrap t q) x = ∫ x in region t, f x * tensor p q x := by
  cases t with
  | none => simp [region,wrap]
  | some T => exact tensor_fold ha.1 hf ha.2 hp (wrap_compact hq ha) (wrap_folds ha.1 hq).1

lemma tensor_wrap_der (hf : LocallyIntegrableOn f univ) (ha : Allowed t f)
    (hp : compactLine p) (hq : testZ t q) :
    ∫ x, f x * tensor p (deriv (wrap t q)) x = ∫ x in region t, f x * tensor p (deriv q) x := by
  cases t with
  | none => simp [region,wrap]
  | some T => exact tensor_fold ha.1 hf ha.2 hp (wrap_compact hq ha).der (wrap_folds ha.1 hq).2

lemma partial_x_test (hf : Partial (1,0) f g) (ha : Allowed t f) (hb : Allowed t g)
    (hp : compactLine p) (hq : testZ t q) :
    (∫ x in region t, g x * tensor p q x) = -(∫ x in region t, f x * tensor (deriv p) q x) := by
  have ht := tensor_test hp (wrap_compact hq ha)
  have h := (partial_iff hf.locallyIntegrableOn hf.locallyIntegrableOn_deriv).mp hf _ ht
  simp_rw [← dx_eq (ht.1.differentiable (by simp) _),dx_tensor] at h
  rwa [tensor_wrap hf.locallyIntegrableOn_deriv hb hp hq,
    tensor_wrap hf.locallyIntegrableOn ha hp.der hq] at h

lemma partial_y_test (hf : Partial (0,1) f g) (ha : Allowed t f) (hb : Allowed t g)
    (hp : compactLine p) (hq : testZ t q) :
    (∫ x in region t, g x * tensor p q x) = -(∫ x in region t, f x * tensor p (deriv q) x) := by
  have ht := tensor_test hp (wrap_compact hq ha)
  have h := (partial_iff hf.locallyIntegrableOn hf.locallyIntegrableOn_deriv).mp hf _ ht
  simp_rw [← dy_eq (ht.1.differentiable (by simp) _),dy_tensor] at h
  rwa [tensor_wrap hf.locallyIntegrableOn_deriv hb hp hq,
    tensor_wrap_der hf.locallyIntegrableOn ha hp hq] at h

end Tangential

