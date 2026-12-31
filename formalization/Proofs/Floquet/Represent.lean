module
public import Proofs.Floquet.Physical

/-! Physical representatives in the complexified mass space.
The phase is removed before taking an equivalence class. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter Galerkin MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {T k β : ℝ} {u v : CField} {x y : Space T} {c : Cells} {b : Frame c T}

abbrev RealPart (x : H T) (f : Field) :=
  (x : Field) =ᵐ[volume.restrict (region (some T))] f

structure Rep (k : ℝ) (x : Space T) (v : CField) : Prop where
  re : RealPart x.ofLp.re (Complex.re ∘ (χ (-k)*v))
  im : RealPart x.ofLp.im (Complex.im ∘ (χ (-k)*v))

lemma represented (k : ℝ) (h : CL2 T v) : ∃ x : Space T, Rep k x v := by
  have h1 : L2Cell (some T) (Complex.re ∘ (χ (-k)*v)) := (phase_l2 (-k) h).re
  have h2 : L2Cell (some T) (Complex.im ∘ (χ (-k)*v)) := (phase_l2 (-k) h).im
  exact ⟨mk (h1.toLp _) (h2.toLp _),h1.coeFn_toLp,h2.coeFn_toLp⟩

lemma lift_rep (b : Frame c T) (k : ℝ) (x : Space T) : Rep k (R b x) (lift b k x) := by
  have he : χ (-k) * lift b k x = join (b.B x.ofLp.re) (b.B x.ofLp.im) := by
    ext p
    simp only [lift,Pi.mul_apply,χ_neg,inv_mul_cancel_left₀ (χ_ne k p)]
  constructor
  · rw [he]
    simp [R,Function.comp_def,join_re]
    exact b.R_ae _
  rw [he]
  simp [R,Function.comp_def,join_im]
  exact b.R_ae _

namespace Rep

lemma eq (hx : Rep k x v) (hy : Rep k y v) : x = y :=
  ext (Lp.ext (hx.re.trans hy.re.symm)) (Lp.ext (hx.im.trans hy.im.symm))

lemma zero : Rep k (0 : Space T) 0 := by
  constructor <;> rw [mul_zero] <;> exact Lp.coeFn_zero ..

lemma add (hx : Rep k x u) (hy : Rep k y v) : Rep k (x+y) (u+v) := by
  constructor
  · refine (Lp.coeFn_add x.ofLp.re y.ofLp.re).trans ?_
    filter_upwards [hx.re,hy.re] with p hp hq
    simp only [Pi.add_apply,hp,hq,Function.comp_apply,Pi.mul_apply,mul_add,Complex.add_re]
  refine (Lp.coeFn_add x.ofLp.im y.ofLp.im).trans ?_
  filter_upwards [hx.im,hy.im] with p hp hq
  simp only [Pi.add_apply,hp,hq,Function.comp_apply,Pi.mul_apply,mul_add,Complex.add_im]

lemma smul (hx : Rep k x u) (a : ℂ) : Rep k (a • x) (a • u) := by
  have he : χ (-k)*(a • u) = a • (χ (-k)*u) := mul_smul_comm ..
  have h {r : ℝ} {z : H T} {f : Field} (hz : RealPart z f) : RealPart (r • z) (r • f) :=
    (Lp.coeFn_smul _ _).trans (hz.mono fun _ hu => congrArg (r • ·) hu)
  constructor
  · rw [he]
    simp only [WithLp.ofLp_smul,TauCeti.Complexification.smul_re]
    refine (Lp.coeFn_sub _ _).trans (((h (r:=a.re) hx.re).sub (h (r:=a.im) hx.im)).trans ?_)
    filter_upwards with p
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Complex.mul_re]
  rw [he]
  simp only [WithLp.ofLp_smul,TauCeti.Complexification.smul_im]
  refine (Lp.coeFn_add _ _).trans (((h (r:=a.im) hx.re).add (h (r:=a.re) hx.im)).trans ?_)
  filter_upwards with p
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Complex.mul_im,add_comm]

lemma sub (hx : Rep k x u) (hy : Rep k y v) : Rep k (x-y) (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (hy.smul (-1))

lemma sum {ι : Type*} {X : ι → Space T} {F : ι → CField} (s : Finset ι)
    (h : ∀ i ∈ s, Rep k (X i) (F i)) :
    Rep k (∑ i ∈ s, X i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma ae (h : Rep k x v) :
    join x.ofLp.re x.ofLp.im =ᵐ[volume.restrict (slab T)] χ (-k)*v := by
  filter_upwards [h.re,h.im] with p hp hq
  simp only [join,hp,hq,Function.comp_apply,Complex.re_add_im]

lemma l2 (h : Rep k x v) : CL2 T v := by
  have hm := (join_l2 (Lp.memLp x.ofLp.re) (Lp.memLp x.ofLp.im)).ae_eq h.ae
  apply (phase_l2 k hm).ae_eq
  filter_upwards with p
  simp only [Pi.mul_apply,χ_neg,mul_inv_cancel_left₀ (χ_ne k p)]

lemma vanish (h : Rep k (0 : Space T) v) (ht : 0 < T) (hp : Twisted T β v)
    (hc : Continuous v) : v = 0 := by
  have ha : Allowed (some T) (fun p => ‖v p‖) := ⟨ht,twisted_modulus hp⟩
  have hh : (fun p => ‖v p‖) = (0 : Field) := by
    apply ha.eq_zero hc.norm
    filter_upwards [h.ae,(zero (k:=k) (T:=T)).ae] with p hx hy
    rw [mul_zero] at hy
    rw [hy,Pi.mul_apply] at hx
    exact norm_eq_zero.mpr ((mul_eq_zero.mp hx.symm).resolve_left (χ_ne _ _))
  exact funext fun p => norm_eq_zero.mp (congrFun hh p)

end Rep
end Tangential.Floquet
