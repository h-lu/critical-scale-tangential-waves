module
public import Proofs.Plane.Mixed

/-! Real two-coordinate calculus and the real Laplacian on the complex
plane. Complex numbers here only supply the Euclidean structure. -/
@[expose] public noncomputable section
namespace Tangential
open InnerProductSpace Laplacian
open scoped ContDiff

abbrev coord := Complex.equivRealProdCLM
def onC (f : Field) := f ∘ coord

lemma smooth_onC {f : Field} {n : ℕ∞ω} (hf : ContDiff ℝ n f) : ContDiff ℝ n (onC f) :=
  hf.comp coord.contDiff

lemma onC_dx {f : Field} (hf : Differentiable ℝ f) :
    (fun z => fderiv ℝ (onC f) z 1) = onC (dx f) := by
  funext z
  unfold onC
  rw [fderiv_comp z (hf _) coord.differentiableAt,ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply,Function.comp_apply,dx_eq (hf _)]
  simp [coord]

lemma onC_dy {f : Field} (hf : Differentiable ℝ f) :
    (fun z => fderiv ℝ (onC f) z Complex.I) = onC (dy f) := by
  funext z
  unfold onC
  rw [fderiv_comp z (hf _) coord.differentiableAt,ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply,Function.comp_apply,dy_eq (hf _)]
  simp [coord]

lemma lap_onC {f : Field} (hf : ContDiff ℝ 2 f) : Δ (onC f) = onC (lap f) := by
  have hc := smooth_onC hf
  have hd := (hc.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have he (z v : ℂ) : fderiv ℝ (fderiv ℝ (onC f)) z v v =
      fderiv ℝ (fun w => fderiv ℝ (onC f) w v) z v := by
    rw [fderiv_clm_apply (hd z) (differentiableAt_const _)]
    simp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  funext z
  rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (onC f)) z 1 1 +
    fderiv ℝ (fderiv ℝ (onC f)) z Complex.I Complex.I = _
  rw [he,he,onC_dx (hf.differentiable (by decide)),onC_dy (hf.differentiable (by decide)),
    congrFun (onC_dx (diff_dx hf)) z,congrFun (onC_dy (diff_dy hf)) z]
  rfl

end Tangential

