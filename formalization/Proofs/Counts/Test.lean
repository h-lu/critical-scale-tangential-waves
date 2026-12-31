module
public import Proofs.Counts.Upper

/-! Second-order testing on a quotient. Only local regularity of the
solution and periodicity are needed for these identities. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {p q : Line} {f : Field} {t : Option ℝ}

lemma testZ.der (h : testZ t q) : testZ t (deriv q) := by
  refine ⟨(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (∞+1) q by simpa using h.1)).2.2,?_⟩
  cases t with
  | none => exact (show HasCompactSupport q from h.2).deriv
  | some T =>
    have hp : Period (transverse q) T := funext fun x =>
      (show Function.Periodic q T from h.2) x.2
    have hd : Differentiable ℝ (transverse q) :=
      (h.1.differentiable (by simp)).comp differentiable_snd
    exact fun z => congrFun (hp.dy hd) (0,z)

lemma tensor_int (hf : Continuous f) (hp : compactLine p) (hq : testZ t q) :
    IntegrableOn (fun x => f x*tensor p q x) (region t) := by
  cases t with
  | none => exact (tensor_integrable (hf.locallyIntegrable.locallyIntegrableOn _) hp hq).integrableOn
  | some T =>
    let S := tsupport p ×ˢ Icc 0 T
    have hs : IsCompact S := hp.2.prod isCompact_Icc
    have hc : Continuous (fun x => f x*tensor p q x) :=
      hf.mul ((hp.1.continuous.comp continuous_fst).mul (hq.1.continuous.comp continuous_snd))
    have hi := hc.continuousOn.integrableOn_compact hs (μ := volume)
    have he : S.indicator (fun x => f x*tensor p q x) =ᵐ[volume.restrict (region (some T))]
        (fun x => f x*tensor p q x) := by
      filter_upwards [ae_restrict_mem (region_meas (some T))] with x hx
      by_cases hx' : x.1 ∈ tsupport p
      · exact indicator_of_mem (show x ∈ S from ⟨hx',Ioo_subset_Icc_self hx⟩) _
      · have hh : p x.1 = 0 := notMem_tsupport_iff_eventuallyEq.mp hx' |>.eq_of_nhds
        simp [tensor,hh,indicator,S,hx']
    exact (hi.integrable_indicator hs.measurableSet).integrableOn.congr he

lemma partial_x_classical (hf : ContDiff ℝ 1 f) : Partial (1,0) f (dx f) :=
  (weak_jet_iff.mp (jet_weak hf)).1
lemma partial_y_classical (hf : ContDiff ℝ 1 f) : Partial (0,1) f (dy f) :=
  (weak_jet_iff.mp (jet_weak hf)).2

lemma lap_test (hf : ContDiff ℝ 2 f) (ha : Allowed t f) (hp : compactLine p) (hq : testZ t q) :
    (∫ x in region t, lap f x * tensor p q x) =
      (∫ x in region t, f x * tensor (deriv (deriv p)) q x) +
      ∫ x in region t, f x * tensor p (deriv (deriv q)) x := by
  have h1 := hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have h2 := ha.dy (hf.differentiable (by decide))
  have h3 := contDiff_dy (m := 1) hf (by decide)
  simp only [lap,Pi.add_apply,add_mul]
  rw [integral_add (tensor_int (cont_ddx hf) hp hq) (tensor_int (cont_ddy hf) hp hq),
    partial_x_test (partial_x_classical (contDiff_dx hf (by decide))) ha.dx ha.dx.dx hp hq,
    partial_x_test (partial_x_classical h1) ha ha.dx hp.der hq,
    partial_y_test (partial_y_classical h3) h2 (h2.dy (diff_dy hf)) hp hq,
    partial_y_test (partial_y_classical h1) ha h2 hp hq.der,neg_neg,neg_neg]

end Tangential

