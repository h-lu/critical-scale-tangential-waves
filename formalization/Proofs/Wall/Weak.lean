module
public import Proofs.Wall.Rep

/-! The two weak coordinates, expressed in the local directional
derivative API of Tau Ceti. -/
@[expose] public noncomputable section
namespace Tangential.Wall
open MeasureTheory Set Filter TauCeti
open scoped ContDiff Topology RealInnerProductSpace
variable {S : Set Pt} {v : Jet} {f g φ : Field} {e : Pt}

abbrev W (hs : IsOpen S) (e : Pt) (f g : Field) :=
  HasWeakLineDerivOn volume ⟨S,hs⟩ f g e

lemma compact_eq (h : tsupport φ ⊆ S) (f : Field) :
    (∫ p in S, f p*φ p) = ∫ p, f p*φ p := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  rw [image_eq_zero_of_notMem_tsupport (mt (fun h' => h h') hp),mul_zero]

lemma compact_deriv_eq (h : tsupport φ ⊆ S) (f : Field) (e : Pt) :
    (∫ p in S, f p*fderiv ℝ φ p e) = ∫ p, f p*fderiv ℝ φ p e := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hh : fderiv ℝ φ p = 0 := by
    by_contra hn
    exact hp (h (support_fderiv_subset ℝ (show p ∈ Function.support (fderiv ℝ φ) from hn)))
  rw [hh,zero_apply,mul_zero]

lemma w_iff (hs : IsOpen S) (hf : LocallyIntegrableOn f S) (hg : LocallyIntegrableOn g S) :
    W hs e f g ↔ ∀ φ, testOn S φ →
      (∫ p in S, g p*φ p) = -(∫ p in S, f p*fderiv ℝ φ p e) := by
  rw [W,hasWeakLineDerivOn_iff hf hg]
  constructor
  · intro h φ ht
    have he := h φ ht.1 ht.2.1 ht.2.2
    rw [compact_eq ht.2.2,compact_deriv_eq ht.2.2]
    simpa only [smul_eq_mul,(ht.1.differentiable (by simp) _).lineDeriv_eq_fderiv,mul_comm]
      using (neg_eq_iff_eq_neg.mp he.symm)
  intro h φ hr hc ht
  change tsupport φ ⊆ S at ht
  have he := h φ ⟨hr,hc,ht⟩
  rw [compact_eq ht,compact_deriv_eq ht] at he
  simpa only [smul_eq_mul,(hr.differentiable (by simp) _).lineDeriv_eq_fderiv,mul_comm]
    using (neg_eq_iff_eq_neg.mp he.symm)

lemma weak_iff (hs : IsOpen S) :
    WeakJet S v ↔ W hs (1,0) v.1 v.2.1 ∧ W hs (0,1) v.1 v.2.2 := by
  constructor
  · intro h
    refine ⟨(w_iff hs h.1 h.2.1).mpr (fun φ ht => ?_),
      (w_iff hs h.1 h.2.2.1).mpr (fun φ ht => ?_)⟩
    · simpa only [dx_eq (ht.1.differentiable (by simp) _)] using (h.2.2.2 φ ht).1
    simpa only [dy_eq (ht.1.differentiable (by simp) _)] using (h.2.2.2 φ ht).2
  rintro ⟨hx,hy⟩
  refine ⟨hx.locallyIntegrableOn,hx.locallyIntegrableOn_deriv,hy.locallyIntegrableOn_deriv,
    fun φ ht => ?_⟩
  simp only [dx_eq (ht.1.differentiable (by simp) _),dy_eq (ht.1.differentiable (by simp) _)]
  exact ⟨(w_iff hs hx.locallyIntegrableOn hx.locallyIntegrableOn_deriv).mp hx φ ht,
    (w_iff hs hy.locallyIntegrableOn hy.locallyIntegrableOn_deriv).mp hy φ ht⟩

lemma smooth_weak (hs : IsOpen S) (hf : ContDiffOn ℝ 1 f S) : WeakJet S (jet f) := by
  have h := hf.hasWeakFDerivOn_fderiv (μ:=volume) (Ω:=⟨S,hs⟩)
  refine (weak_iff hs).mpr ⟨(h.hasWeakLineDerivOn _).congr_ae_deriv ?_,
    (h.hasWeakLineDerivOn _).congr_ae_deriv ?_⟩
  · filter_upwards [ae_restrict_mem hs.measurableSet] with p hp
    exact (dx_eq ((hf.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp))).symm
  filter_upwards [ae_restrict_mem hs.measurableSet] with p hp
  exact (dy_eq ((hf.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp))).symm

lemma test_form (hs : IsOpen S) (φ : Test S) : HOne S (jet φ.val) :=
  ⟨smooth_weak hs (φ.property.1.of_le (by simp)).contDiffOn,testL φ,testX φ,testY φ⟩

lemma J_injective (hs : IsOpen S) : Function.Injective (J S) := by
  intro u v h
  have hu := (weak_iff hs).mp (represents u).form.1
  have hv := (weak_iff hs).mp (represents v).form.1
  have he : (rep u).1 =ᵐ[μ S] (rep v).1 := by simp only [rep,h]; exact EventuallyEq.rfl
  exact ext h (Lp.ext ((hu.1.congr_ae he).ae_eq hv.1)) (Lp.ext ((hu.2.congr_ae he).ae_eq hv.2))

end Tangential.Wall
