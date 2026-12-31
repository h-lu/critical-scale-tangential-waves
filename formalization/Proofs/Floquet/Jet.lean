module
public import Proofs.Floquet.Mass

/-! Complex jets, their real coordinates and linear combinations in
the full distributional form domain of the statement. -/
public noncomputable section
namespace Tangential
open Floquet MeasureTheory
open scoped ContDiff
variable {T β : ℝ} {v u : CField} {f g : CJet}

lemma c_slice_x (h : Differentiable ℝ v) (p : Pt) :
    DifferentiableAt ℝ (fun t => v (t,p.2)) p.1 :=
  (h.comp (differentiable_id.prodMk (differentiable_const p.2))) _
lemma c_slice_y (h : Differentiable ℝ v) (p : Pt) :
    DifferentiableAt ℝ (fun t => v (p.1,t)) p.2 :=
  (h.comp ((differentiable_const p.1).prodMk differentiable_id)) _

lemma split_cjet (L : ℂ →L[ℝ] ℝ) (hv : Differentiable ℝ v) :
    splitJet L (cjet v) = jet (L ∘ v) := by
  have he {r : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ r t) :
      L (deriv r t) = deriv (fun s => L (r s)) t := by
    simpa only [zero_apply,zero_add] using
      ((hasDerivAt_const t L).clm_apply h.hasDerivAt).deriv.symm
  exact Prod.ext rfl (Prod.ext (funext fun p => he (c_slice_x hv p))
    (funext fun p => he (c_slice_y hv p)))

lemma re_cjet (hv : Differentiable ℝ v) :
    reJet (cjet v) = jet (Complex.re ∘ v) := split_cjet Complex.reCLM hv
lemma im_cjet (hv : Differentiable ℝ v) :
    imJet (cjet v) = jet (Complex.im ∘ v) := split_cjet Complex.imCLM hv

lemma cjet_add (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) : cjet (u+v) = cjet u+cjet v :=
  Prod.ext rfl (Prod.ext (funext fun p => deriv_add (c_slice_x hu p) (c_slice_x hv p))
    (funext fun p => deriv_add (c_slice_y hu p) (c_slice_y hv p)))
lemma cjet_smul (a : ℂ) (u : CField) : cjet (a • u) = a • cjet u :=
  Prod.ext rfl (Prod.ext
    (funext fun p => deriv_const_mul_field (v:=fun s => u (s,p.2)) a)
    (funext fun p => deriv_const_mul_field (v:=fun t => u (p.1,t)) a))
lemma cjet_zero : cjet 0 = 0 := by
  simpa using cjet_smul (0:ℂ) (0 : CField)

lemma re_add (u v : CField) :
    Complex.re ∘ (u+v) = (Complex.re ∘ u)+(Complex.re ∘ v) :=
  funext fun _ => Complex.add_re ..
lemma im_add (u v : CField) :
    Complex.im ∘ (u+v) = (Complex.im ∘ u)+(Complex.im ∘ v) :=
  funext fun _ => Complex.add_im ..
lemma re_smul (a : ℂ) (v : CField) :
    Complex.re ∘ (a • v) = a.re • (Complex.re ∘ v) + (-a.im) • (Complex.im ∘ v) := by
  ext p
  simp [Complex.mul_re,sub_eq_add_neg]
lemma im_smul (a : ℂ) (v : CField) :
    Complex.im ∘ (a • v) = a.im • (Complex.re ∘ v) + a.re • (Complex.im ∘ v) := by
  ext p
  simp [Complex.mul_im,add_comm]

lemma reJet_add (f g : CJet) : reJet (f+g) = reJet f + reJet g :=
  Prod.ext (re_add ..) (Prod.ext (re_add ..) (re_add ..))
lemma imJet_add (f g : CJet) : imJet (f+g) = imJet f + imJet g :=
  Prod.ext (im_add ..) (Prod.ext (im_add ..) (im_add ..))
lemma reJet_smul (a : ℂ) (f : CJet) :
    reJet (a • f) = a.re • reJet f + (-a.im) • imJet f :=
  Prod.ext (re_smul ..) (Prod.ext (re_smul ..) (re_smul ..))
lemma imJet_smul (a : ℂ) (f : CJet) :
    imJet (a • f) = a.im • reJet f + a.re • imJet f :=
  Prod.ext (im_smul ..) (Prod.ext (im_smul ..) (im_smul ..))

namespace TwistDomain
lemma real (h : TwistDomain T β f) : WeakJet Set.univ (reJet f) ∧ Confined (slab T) (reJet f) :=
  ⟨h.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
lemma imag (h : TwistDomain T β f) : WeakJet Set.univ (imJet f) ∧ Confined (slab T) (imJet f) :=
  ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
lemma l2 (h : TwistDomain T β f) : CL2 T f.1 := by
  rw [← join_eq f.1]
  exact join_l2 h.real.2.1.1 h.imag.2.1.1
lemma x (h : TwistDomain T β f) : CL2 T f.2.1 := by
  rw [← join_eq f.2.1]
  exact join_l2 h.real.2.1.2.1 h.imag.2.1.2.1
lemma y (h : TwistDomain T β f) : CL2 T f.2.2 := by
  rw [← join_eq f.2.2]
  exact join_l2 h.real.2.1.2.2 h.imag.2.1.2.2

lemma zero (ht : 0 < T) (β : ℝ) : TwistDomain T β 0 := by
  have h := CellForm.zero (t:=some T) (f:=0) ⟨ht,rfl⟩
  have hr : reJet 0 = 0 := by simp [reJet,splitJet,Function.comp_def]; rfl
  have hi : imJet 0 = 0 := by simp [imJet,splitJet,Function.comp_def]; rfl
  unfold TwistDomain
  rw [hr,hi]
  exact ⟨ht,.zero T β,.zero T β,.zero T β,h.1,h.1,h.2.1,h.2.1⟩

lemma add (h : TwistDomain T β f) (k : TwistDomain T β g) : TwistDomain T β (f+g) := by
  unfold TwistDomain
  rw [reJet_add,imJet_add]
  exact ⟨h.1,h.2.1.add k.2.1,h.2.2.1.add k.2.2.1,h.2.2.2.1.add k.2.2.2.1,
    h.real.1.add k.real.1,h.imag.1.add k.imag.1,h.real.2.add k.real.2,h.imag.2.add k.imag.2⟩

lemma smul (h : TwistDomain T β f) (a : ℂ) : TwistDomain T β (a • f) := by
  unfold TwistDomain
  rw [reJet_smul,imJet_smul]
  exact ⟨h.1,h.2.1.smul a,h.2.2.1.smul a,h.2.2.2.1.smul a,
    (h.real.1.smul _).add (h.imag.1.smul _),(h.real.1.smul _).add (h.imag.1.smul _),
    (h.real.2.smul _).add (h.imag.2.smul _),(h.real.2.smul _).add (h.imag.2.smul _)⟩

lemma sub (h : TwistDomain T β f) (k : TwistDomain T β g) : TwistDomain T β (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma sum {ι : Type*} (ht : 0 < T) {F : ι → CJet} (s : Finset ι)
    (h : ∀ i ∈ s, TwistDomain T β (F i)) : TwistDomain T β (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero ht β
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end TwistDomain
end Tangential
