module
public import Proofs.Floquet.Green

/-! Complex linearity and orthogonality of all classical solutions,
including those supplied only through the R2 predicate. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Floquet
open scoped ContDiff InnerProductSpace
variable {T β a d k : ℝ} {u v : CField} {U : Field} {x y : Space T}

lemma cont_re {n : ℕ∞ω} (hv : ContDiff ℝ n v) : ContDiff ℝ n (Complex.re ∘ v) :=
  Complex.reCLM.contDiff.comp hv
lemma cont_im {n : ℕ∞ω} (hv : ContDiff ℝ n v) : ContDiff ℝ n (Complex.im ∘ v) :=
  Complex.imCLM.contDiff.comp hv

lemma cLap_add (h : ContDiff ℝ 2 u) (g : ContDiff ℝ 2 v) : cLap (u+v) = cLap u + cLap v := by
  funext p
  simp only [cLap,re_add,im_add,Pi.add_apply,
    lap_add (cont_re h).contDiffAt (cont_re g).contDiffAt,
    lap_add (cont_im h).contDiffAt (cont_im g).contDiffAt,Complex.ofReal_add]
  ring

lemma cLap_smul (h : ContDiff ℝ 2 u) (r : ℂ) : cLap (r • u) = r • cLap u := by
  have he (a b : ℝ) (p : Pt) :
      lap (a • (Complex.re ∘ u) + b • (Complex.im ∘ u)) p =
      a*lap (Complex.re ∘ u) p + b*lap (Complex.im ∘ u) p := by
    rw [lap_add (f:=a • (Complex.re ∘ u)) (g:=b • (Complex.im ∘ u)) ((cont_re h).const_smul a).contDiffAt ((cont_im h).const_smul b).contDiffAt,
      lap_smul,lap_smul]
    rfl
  funext p
  simp only [cLap,re_smul,im_smul,he]
  apply Complex.ext <;> simp [cLap,Complex.mul_re,Complex.mul_im] <;> ring

namespace TwistEquation

lemma zero (T β : ℝ) (U : Field) (a : ℝ) : TwistEquation T β U a 0 := by
  refine equation_iff.mpr ⟨contDiff_const,.zero T β,MemLp.zero,?_,?_⟩
  · rw [show Complex.re ∘ (0 : CField) = 0 by ext; simp]
    simp [lap]
  rw [show Complex.im ∘ (0 : CField) = 0 by ext; simp]
  simp [lap]

lemma add (h : TwistEquation T β U a u) (g : TwistEquation T β U a v) :
    TwistEquation T β U a (u+v) := by
  refine ⟨h.1.add g.1,h.2.1.add g.2.1,(h.2.1.add g.2.1).dy,h.2.2.2.1.add g.2.2.2.1,fun p => ?_⟩
  rw [cLap_add h.1 g.1,Pi.add_apply,Pi.add_apply]
  linear_combination h.2.2.2.2 p + g.2.2.2.2 p

lemma smul (h : TwistEquation T β U a u) (r : ℂ) : TwistEquation T β U a (r • u) := by
  refine ⟨h.1.const_smul r,h.2.1.smul r,(h.2.1.smul r).dy,h.2.2.2.1.const_smul r,fun p => ?_⟩
  rw [cLap_smul h.1]
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination r * h.2.2.2.2 p

lemma sum {ι : Type*} {v : ι → CField} (s : Finset ι)
    (h : ∀ i ∈ s, TwistEquation T β U a (v i)) : TwistEquation T β U a (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero T β U a
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma orthogonal (h : TwistEquation T β U a u) (g : TwistEquation T β U d v)
    (ht : 0 < T) (hu : Matched U) (hd : a ≠ d) (hx : Rep k x u) (hy : Rep k y v) :
    ⟪x,y⟫_ℂ = 0 := by
  have he (z : ℂ) : (⟪x,z • y⟫_ℂ).re = 0 := by
    have h1 := green_weak hu (h.domain ht hu) (g.smul z) hx (hy.smul z)
    have h2 := green_weak hu ((g.smul z).domain ht hu) h (hy.smul z) hx
    rw [E_comm,← inner_conj_symm] at h2
    simp only [Complex.conj_re] at h2
    apply (mul_eq_zero.mp (show (a-d)*(⟪x,z • y⟫_ℂ).re = 0 by linarith only [h1,h2])).resolve_left
    exact sub_ne_zero.mpr hd
  exact Complex.ext (by simpa using he 1) (by
    have hi := he Complex.I
    rw [inner_smul_right,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at hi
    exact neg_eq_zero.mp hi)

end TwistEquation
end Tangential
