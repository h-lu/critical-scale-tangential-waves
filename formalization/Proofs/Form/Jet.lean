module
public import Proofs.Form.Flux

/-! A classical jet satisfies both distributional identities on the whole
plane. Periods are imposed on all three entries before passing to the form. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped ContDiff Topology

def jet (f : Field) : Jet := (f,dx f,dy f)
variable {f g : Field} {t : Option ℝ}

lemma int_product_test (hf : Continuous f) (hg : Continuous g) (h : HasCompactSupport g) :
    Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport h.mul_left

lemma classical_ibp (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) (h : HasCompactSupport g)
    (v : Pt) :
    (∫ x, fderiv ℝ f x v * g x) = -(∫ x, f x * fderiv ℝ g x v) := by
  have h1 : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h3 : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (h.fderiv ℝ).comp_left (g := fun L : Pt →L[ℝ] ℝ => L v) rfl
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_product_test h1 hg.continuous h) (int_product_test hf.continuous h2 h3)
    (int_product_test hf.continuous hg.continuous h)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable (by simp) x),neg_neg]

lemma jet_weak (hf : ContDiff ℝ 1 f) : WeakJet univ (jet f) := by
  have h1 := (contDiff_dx (m := 0) hf (by decide)).continuous
  have h2 := (contDiff_dy (m := 0) hf (by decide)).continuous
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    h1.locallyIntegrable.locallyIntegrableOn _,h2.locallyIntegrable.locallyIntegrableOn _,
    fun g hg => ?_⟩
  simp only [jet,Measure.restrict_univ,dx_eq (hf.differentiable one_ne_zero _),
    dy_eq (hf.differentiable one_ne_zero _),dx_eq (hg.1.differentiable (by simp) _),
    dy_eq (hg.1.differentiable (by simp) _)]
  exact ⟨classical_ibp hf hg.1 hg.2.1 _,classical_ibp hf hg.1 hg.2.1 _⟩

lemma jet_form (hf : ContDiff ℝ 1 f) (ha : Allowed t f)
    (hi : Confined (region t) (jet f)) : CellForm t (jet f) := by
  refine ⟨jet_weak hf,hi,?_⟩
  cases t with
  | none => trivial
  | some T => exact ⟨ha.1,ha.2,ha.2.dx,ha.2.dy (hf.differentiable one_ne_zero)⟩

end Tangential

