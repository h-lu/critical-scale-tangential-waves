module
public import Proofs.Data.Decay

/-! A classical zero on the axis gives exactly the R2 distributional
condition on the zero extension. -/
public noncomputable section
namespace Tangential.Trace
open MeasureTheory Set Filter
open scoped ContDiff
variable {f g : Field}

lemma cut_eq (f : Field) : cutPositive f = plus.indicator f := by
  ext x
  by_cases hx : 0 < x.1
  · simp [cutPositive,plus,hx]
  · simp [cutPositive,plus,hx]

lemma compact_x (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    HasCompactSupport (dx f) := by
  have h : HasCompactSupport (fun x => fderiv ℝ f x ((1,0):Pt)) :=
    (hs.fderiv ℝ).comp_left (g := fun L : Pt →L[ℝ] ℝ => L (1,0)) rfl
  simpa only [show dx f = _ from funext (fun x => dx_eq (hf.differentiable one_ne_zero x))] using h

lemma compact_y (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    HasCompactSupport (dy f) := by
  have h : HasCompactSupport (fun x => fderiv ℝ f x ((0,1):Pt)) :=
    (hs.fderiv ℝ).comp_left (g := fun L : Pt →L[ℝ] ℝ => L (0,1)) rfl
  simpa only [show dy f = _ from funext (fun x => dy_eq (hf.differentiable one_ne_zero x))] using h

lemma cut_dx (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hz : ∀ z, f (0,z) = 0) :
    (∫ x in plus, dx f x) = 0 := by
  have hi : Integrable (plus.indicator (dx f)) (volume.prod volume) :=
    ((contDiff_dx (m := 0) hf (by decide)).continuous.integrable_of_hasCompactSupport
      (compact_x hf hs)).indicator plus_meas
  rw [← integral_indicator plus_meas]
  change (∫ x, plus.indicator (dx f) x ∂volume.prod volume) = 0
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun z => ?_
  let g : Line := fun x => f (x,z)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.prodMk contDiff_const)
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_fst) ?_
    exact fun x hx => ⟨(x,z),subset_tsupport f hx,rfl⟩
  have he : (fun x => plus.indicator (dx f) (x,z)) = (Ioi 0).indicator (deriv g) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show (x,z) ∈ plus from hx),indicator_of_mem (mem_Ioi.mpr hx)]; rfl
    rw [indicator_of_notMem (show (x,z) ∉ plus from hx),indicator_of_notMem (show x ∉ Ioi 0 from hx)]
  change (∫ x, plus.indicator (dx f) (x,z)) = 0
  rw [he,integral_indicator measurableSet_Ioi,hc.integral_Ioi_deriv_eq hg]
  exact neg_eq_zero.mpr (hz z)

lemma cut_dy (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : (∫ x in plus, dy f x) = 0 := by
  have hi : Integrable (dy f) (volume.prod volume) :=
    (contDiff_dy (m := 0) hf (by decide)).continuous.integrable_of_hasCompactSupport
      (compact_y hf hs)
  have hj : Integrable f (volume.prod volume) := hf.continuous.integrable_of_hasCompactSupport hs
  rw [← integral_indicator plus_meas]
  change (∫ x, plus.indicator (dy f) x ∂volume.prod volume) = 0
  rw [integral_prod _ (hi.indicator plus_meas)]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
  by_cases hp : 0 < x
  · simp [plus,hp,indicator]
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun z => slice_y (hf.differentiable one_ne_zero) (x,z)) hx hy
  simp [plus,hp,indicator]

lemma classical_zero (hf : ContDiff ℝ 1 f) (hz : ∀ z, f (0,z) = 0) :
    ZeroNormalTrace (jet f) := by
  have h1 := (contDiff_dx (m := 0) hf (by decide)).continuous
  have h2 := (contDiff_dy (m := 0) hf (by decide)).continuous
  simp only [ZeroNormalTrace,jet,cut_eq]
  refine ⟨(hf.continuous.locallyIntegrable.indicator plus_meas).locallyIntegrableOn _,
    (h1.locallyIntegrable.indicator plus_meas).locallyIntegrableOn _,
    (h2.locallyIntegrable.indicator plus_meas).locallyIntegrableOn _,?_⟩
  intro g hg
  have hc : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  have hp : ContDiff ℝ 1 (f*g) := hf.mul hc
  have hs : HasCompactSupport (f*g) := hg.2.1.mul_left
  have h3 := (contDiff_dx (m := 0) hc (by decide)).continuous
  have h4 := (contDiff_dy (m := 0) hc (by decide)).continuous
  simp only [Measure.restrict_univ,← indicator_mul_left,integral_indicator plus_meas]
  constructor
  · have h := cut_dx hp hs (fun z => by simp [hz])
    rw [dx_mul (hf.differentiable one_ne_zero) (hc.differentiable one_ne_zero)] at h
    simp only [Pi.add_apply,Pi.mul_apply] at h
    rw [integral_add (int_product_test h1 hc.continuous hg.2.1).integrableOn
      (int_product_test hf.continuous h3 (compact_x hc hg.2.1)).integrableOn] at h
    exact eq_neg_of_add_eq_zero_left h
  · have h := cut_dy hp hs
    rw [dy_mul (hf.differentiable one_ne_zero) (hc.differentiable one_ne_zero)] at h
    simp only [Pi.add_apply,Pi.mul_apply] at h
    rw [integral_add (int_product_test h2 hc.continuous hg.2.1).integrableOn
      (int_product_test hf.continuous h4 (compact_y hc hg.2.1)).integrableOn] at h
    exact eq_neg_of_add_eq_zero_left h

end Tangential.Trace
