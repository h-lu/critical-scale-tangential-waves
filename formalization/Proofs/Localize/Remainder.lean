module
public import Proofs.Localize.Chop

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Flat
variable {O : Set Pt} {u v : V} {a : SupField} {η F : Field} {b : Jet}

def first (a : SupField) (h : Cut O η) := h.x.weight - a*h.y.weight
def second (a : SupField) (h : Cut O η) := h.y.weight - a*first a h

lemma first_apply (p : Pt) (a : SupField) (h : Cut O η) :
    first a h p = dx η p - a p * dy η p := rfl
lemma second_apply (p : Pt) (a : SupField) (h : Cut O η) :
    second a h p = dy η p - a p * first a h p := rfl

lemma first_move (h : Cut O η) (ha : ContDiff ℝ ∞ (move a)) :
    ContDiff ℝ ∞ (move (first a h)) := by
  have he : move (first a h) = fun t => move h.x.weight t - move a t * move h.y.weight t :=
    funext fun _ => BoundedContinuousFunction.ext fun _ => rfl
  rw [he];exact h.x.moving.sub (ha.mul h.y.moving)

lemma second_move (h : Cut O η) (ha : ContDiff ℝ ∞ (move a)) :
    ContDiff ℝ ∞ (move (second a h)) := by
  have he : move (second a h) = fun t => move h.y.weight t - move a t * move (first a h) t :=
    funext fun _ => BoundedContinuousFunction.ext fun _ => rfl
  rw [he];exact h.y.moving.sub (ha.mul (first_move h ha))

lemma rep_tangent (a : SupField) (hu : Rep u b) :
    ⇑(tangent a u) =ᵐ[μ D] Shear.tan a b :=
  (Lp.coeFn_sub ..).trans (hu.x.sub (mult_rep a hu.y))

lemma j_chop (h : Cut O η) (hu : Rep u b) (hv : Rep v (chop η b)) :
    j v = mult h.weight (j u) := Lp.ext (hv.val.trans (mult_rep h.weight hu.val).symm)
lemma x_chop (h : Cut O η) (hu : Rep u b) (hv : Rep v (chop η b)) :
    x v = mult h.weight (x u) + mult h.x.weight (j u) :=
  Lp.ext (hv.x.trans ((Lp.coeFn_add ..).trans
    ((mult_rep h.weight hu.x).add (mult_rep h.x.weight hu.val))).symm)
lemma y_chop (h : Cut O η) (hu : Rep u b) (hv : Rep v (chop η b)) :
    y v = mult h.weight (y u) + mult h.y.weight (j u) :=
  Lp.ext (hv.y.trans ((Lp.coeFn_add ..).trans
    ((mult_rep h.weight hu.y).add (mult_rep h.y.weight hu.val))).symm)

lemma tan_chop (a : SupField) (h : Cut O η) (hu : Rep u b) (hv : Rep v (chop η b)) :
    tangent a v = mult h.weight (tangent a u) + mult (first a h) (j u) := by
  rw [tangent_apply,tangent_apply,x_chop h hu hv,y_chop h hu hv,first]
  simp only [map_add,map_sub,sub_apply,mult_mul,mul_comm a]
  abel

def ordinary (a : SupField) (h : Cut O η) (u : V) (f : M) :=
  f + mult h.weight (j u) - mult (first a h) (tangent a u) - mult h.y.weight (y u)
def gx (a : SupField) (h : Cut O η) (u : V) := mult (first a h) (j u)
def gy (a : SupField) (h : Cut O η) (u : V) := mult (second a h) (j u)

lemma loads {n : ℕ} (h : Cut O η) (ha : ContDiff ℝ ∞ (move a)) (hu : High n u)
    {f : M} (hf : Reg n f) :
    Reg n (ordinary a h u f) ∧ Reg (n+1) (gx a h u) ∧ Reg (n+1) (gy a h u) := by
  have ht : Reg n (tangent a u) := hu.horiz.sub (hu.vert.mult (ha.of_le (by simp)))
  exact ⟨((hf.add (hu.mass.mult (h.moving.of_le (by simp)))).sub
    (ht.mult ((first_move h ha).of_le (by simp)))).sub
      (hu.vert.mult (h.y.moving.of_le (by simp))),
    hu.extra.mult ((first_move h ha).of_le (by simp)),
    hu.extra.mult ((second_move h ha).of_le (by simp))⟩

end Flat

end Tangential.Wall
