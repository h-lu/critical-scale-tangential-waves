module
public import Proofs.CylPatch.Principal

/-! The exact equation in translated graph coordinates with lower order commutator terms. -/
@[expose] public noncomputable section
namespace Tangential.CylPatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylBase CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

variable {d e j k₁ : SupField}

variable (a : Coeff T) (b : Frame c T) (hχ : Strip T R χ) (hζ : Strip T S ζ)
  (t : Pt) (x : H T)

def mulAt (hζ : Strip T S ζ) (hf : Smooth T f) (t : Pt) : H T →L[ℝ] H T :=
  Wall.mult (localize hζ hf t)

lemma weight_eq (hp : Covers R ζ) :
    CylStrip.move hχ t (weight b x) =
      mulAt hζ (upper b.lines T) t (low b hχ t x) := by
  refine b.input_dense.induction_on
    (p:=fun x => CylStrip.move hχ t (weight b x) =
      mulAt hζ (upper b.lines T) t (low b hχ t x)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  have hw := u.good.weighted b.lines.isUpper
  apply Lp.ext
  refine (move_rep b hχ t (weight_ae b u) hw.period hw.smooth.continuous).trans
    (EventuallyEq.trans ?_ (Wall.mult_rep (localize hζ (upper b.lines T) t) (low_ae b hχ t u)).symm)
  filter_upwards with p
  simp only [Pi.mul_apply,push,localize_apply]
  rw [← mul_assoc,← mul_assoc,mul_comm _ (χ p),← mul_assoc,hp.mul hχ]

def loss :=
  mulAt hζ a.hd t (extra b hχ t 3 x) + mulAt hζ a.he t (extra b hχ t 5 x) +
    mulAt hζ a.hj t (extra b hχ t 1 x) + mulAt hζ a.hk t (extra b hχ t 2 x)

lemma change_eq (hp : Covers R ζ) :
    change b (localize hζ a.hd t) (localize hζ a.he t) (localize hζ a.hj t)
      (localize hζ a.hk t) (graph b hχ t x) =
    CylStrip.move hχ t (change b a.d a.e a.j a.k x) + loss a b hχ hζ t x := by
  simp only [change,term,add_apply,ContinuousLinearMap.comp_apply,
    component_eq b hχ t x 3 (by decide),component_eq b hχ t x 5 (by decide),
    component_eq b hχ t x 1 (by decide),component_eq b hχ t x 2 (by decide),
    map_add,move_mult b hχ hζ hp a.hd,move_mult b hχ hζ hp a.he,
    move_mult b hχ hζ hp a.hj,move_mult b hχ hζ hp a.hk,loss,mulAt,part]
  abel

def potential :=
  let W := mulAt hζ (upper b.lines T) t (low b hχ t x)
  (2:ℝ) • W + mulAt hζ a.hm t W

theorem equation (hp : Covers R ζ) :
    principal a b hζ t (graph b hχ t x) = CylStrip.move hχ t (a.operator b x) +
      commutator b hχ t x - potential a b hχ hζ t x - loss a b hχ hζ t x := by
  rw [principal,sub_apply,one_apply_eq_self,change_eq a b hχ hζ t x hp]
  simp only [Coeff.operator,op,sub_apply,map_sub,diagonal_apply,map_add,
    move_mult b hχ hζ hp a.hm,graph,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    weight_eq b hχ hζ t x hp,potential,mulAt]
  abel

end Tangential.CylPatch
