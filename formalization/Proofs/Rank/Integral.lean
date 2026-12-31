module
public import Proofs.Rank.Charge

/-! Integrated error estimates on one element and at infinity. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set

def energy (v d p : Line) : Line := fun x => d x^2 + p x*v x^2
def pair (v : Line) : Line := fun x => Egauss x*v x
structure Admissible (v d p : Line)  : Prop extends Path v d where
  mass : MemLp v 2
  weight : Integrable (fun x => p x*v x^2)

variable {v d p : Line}

lemma Admissible.int (h : Admissible v d p) : Integrable (energy v d p) := h.sq.add h.weight
lemma Admissible.prod (h : Admissible v d p) : Integrable (pair v) :=
  E_l2.integrable_mul h.mass

lemma cont_int {f : Line} (hf : Continuous f) (a b : ℝ) :
    Integrable f (volume.restrict (Ioc a b)) := hf.integrableOn_Ioc

set_option maxHeartbeats 500000 in
lemma Admissible.chunk (h : Admissible v d p) {a m j k : ℝ}
    (hm : |m| ≤ 14) (hp : ∀ x, a ≤ x → m+3/200 ≤ p x)
    (hj : |Egauss a-j| ≤ 2/1000000) (hk : |Egauss (a+1/96)-k| ≤ 2/1000000)
    (t : ℝ) :
    fee m (v a) (v (a+1/96)) +
      6500*(2*t*((∫ x in Ioc a (a+1/96), pair v x)-coeff j k (v a) (v (a+1/96))) -
        (cap a-cap (a+1/96))*t^2) ≤ ∫ x in Ioc a (a+1/96), energy v d p x := by
  let b := a+1/96
  let S := Ioc a b
  let l := chord a (v a) (v b)
  let r := chord a j k
  have h₁ : Integrable (fun x => m*l x^2) (volume.restrict S) :=
    cont_int (continuous_const.mul ((chord_cont _ _ _).pow 2)) _ _
  have h₂ : Integrable (pair v) (volume.restrict S) := h.prod.integrableOn
  have h₃ : Integrable (fun x => r x*l x) (volume.restrict S) :=
    cont_int ((chord_cont _ _ _).mul (chord_cont _ _ _)) _ _
  have h₄ : Integrable (fun x => charge x*t^2) (volume.restrict S) :=
    cont_int (charge_cont.mul continuous_const) _ _
  have h₅ : Integrable (fun x => 36864*(v x-l x)^2) (volume.restrict S) :=
    cont_int (continuous_const.mul ((h.cont.sub (chord_cont _ _ _)).pow 2)) _ _
  have h₇ : Integrable (fun x => 2*t*(pair v x-r x*l x)) (volume.restrict S) :=
    (h₂.sub h₃).const_mul _
  have h₆ : Integrable (fun x => 6500*(2*t*(pair v x-r x*l x)-charge x*t^2)) (volume.restrict S) :=
    (h₇.sub h₄).const_mul 6500
  have hi : (∫ x in S, m*l x^2+6500*(2*t*(pair v x-r x*l x)-charge x*t^2)) ≤
      ∫ x in S, p x*v x^2 + 36864*(v x-l x)^2 := by
    apply setIntegral_mono_on (h₁.add h₆) (h.weight.integrableOn.add h₅) measurableSet_Ioc
    intro x hx
    exact local_bound hm (hp x hx.1.le) (E_chord ⟨hx.1.le,hx.2⟩ hj hk) _ _ _
  rw [integral_add h₁ h₆,integral_const_mul (6500:ℝ),integral_sub h₇ h₄,
    integral_const_mul (2*t),integral_sub h₂ h₃,integral_mul_const,
    integral_add h.weight.integrableOn h₅] at hi
  unfold S r l b at hi
  rw [chord_integral,charge_int (by linarith)] at hi
  unfold energy coeff
  rw [fee_eq a,integral_add h.sq.integrableOn h.weight.integrableOn]
  linarith only [h.reserve a,hi]

lemma Admissible.end_bound (h : Admissible v d p)
    (hp : ∀ x, 6 ≤ x → 3/200 ≤ p x) (he : Egauss 6 ≤ 1/1000000000) (t : ℝ) :
    6500*(2*t*(∫ x in Ioi 6, pair v x)-cap 6*t^2) ≤ ∫ x in Ioi 6, energy v d p x := by
  have hi : (∫ x in Ioi (6:ℝ), 6500*(2*t*pair v x-1000000*Egauss x^2*t^2)) ≤
      ∫ x in Ioi 6, energy v d p x := by
    apply setIntegral_mono_on (((h.prod.const_mul _).sub
      ((E_sq_int.const_mul _).mul_const _)).const_mul _).integrableOn
      h.int.integrableOn measurableSet_Ioi
    intro x hx
    simp only [Pi.sub_apply,pair,energy]
    linarith only [sq_nonneg (1000*t*Egauss x-v x/1000),sq_nonneg (d x),sq_nonneg (v x),
      mul_le_mul_of_nonneg_right (hp x hx.le) (sq_nonneg (v x))]
  rw [integral_const_mul,integral_sub (h.prod.const_mul _).integrableOn
    ((E_sq_int.const_mul _).mul_const _).integrableOn,integral_const_mul,
    integral_mul_const,integral_const_mul] at hi
  have hh : 1000000*(∫ x in Ioi (6:ℝ), Egauss x^2) ≤ cap 6 := by
    unfold cap; linarith [E_tail (by norm_num) he]
  linarith only [hi,mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

end Tangential.Rank
