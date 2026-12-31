module
public import Proofs.NeumannGap.Subspace

/-! Recovering the inhomogeneous equation by symmetrizing scalar test functions. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {A : Weight} {u : graph A} {g k : Line} {K : H} {κ t : ℝ}

def double (φ : Test) : Test := ⟨fun x => φ.1 x + φ.1 (-x),
  φ.2.1.add (φ.2.1.comp contDiff_neg),φ.2.2.add (φ.2.2.comp_homeomorph (Homeomorph.neg ℝ))⟩

lemma double_deriv (φ : Test) (x : ℝ) :
    deriv (double φ).1 x = deriv φ.1 x + -deriv φ.1 (-x) := by
  have h := φ.2.1.differentiable (by simp)
  exact ((h x).hasDerivAt.add (show HasDerivAt (fun y => φ.1 (-y)) (-deriv φ.1 (-x)) x by
    simpa using! (h (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)).deriv

lemma double_mem (A : Weight) (φ : Test) : embed A (double φ) ∈ pairs A := by
  apply of_sym (test_ae (double φ)) (testD_ae (double φ))
  · intro t; simp [double,add_comm]
  intro t
  rw [double_deriv,double_deriv,neg_neg]
  ring

lemma twice {f p : Line} (hi : Integrable f) (he : ∀ᵐ t, p t = f t + f (-t)) :
    (∫ t, p t) = 2 * ∫ t, f t := by
  have hh : Integrable (fun t => f (-t)) := (Measure.measurePreserving_neg _).integrable_comp_of_integrable hi
  rw [integral_congr_ae he,integral_add hi hh,integral_neg_eq_self,two_mul]

lemma sym_weak (hu : u ∈ pairs A) (hg : Continuous g) (he : ∀ t, g (-t) = g t)
    (h : ∀ φ : Test, embed A φ ∈ pairs A →
      (∫ x, deriv φ.1 x * D A u x) = -(∫ x, φ.1 x * g x)) :
    Weak (D A u) g := by
  refine (weak_iff (loc _) hg.locallyIntegrable).mpr fun φ => ?_
  have ht := h (double φ) (double_mem A φ)
  have hi := (Lp.memLp _ |>.ae_eq (testD_ae φ)).integrable_mul (Lp.memLp (D A u))
  have hj : Integrable (fun t => φ.1 t * g t) := (φ.2.1.continuous.mul hg).integrable_of_hasCompactSupport φ.2.2.mul_right
  have h₁ : (∫ x, deriv (double φ).1 x * D A u x) = 2 * ∫ x, deriv φ.1 x * D A u x := by
    apply twice hi
    filter_upwards [grad_odd hu] with x hx
    simp only [double_deriv,Pi.mul_apply,hx]
    ring
  have h₂ : (∫ x, (double φ).1 x * g x) = 2 * ∫ x, φ.1 x * g x := by
    apply twice hj
    exact Eventually.of_forall fun x => by simp [double,he,add_mul]
  rw [h₁,h₂] at ht
  linarith

end Tangential.NeumannGap

