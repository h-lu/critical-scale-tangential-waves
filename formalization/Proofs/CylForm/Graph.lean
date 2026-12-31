module
public import Proofs.CylForm.Green

/-! Symmetry on the graph and identification with the maximal classical domain. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System
variable (d : System c T M V)

def op := d.coeff.operator d.frame
def inv := d.op.inverse

lemma invertible : d.op.IsInvertible := CylPatch.as_inv d.unit

@[simp] lemma op_inv (x : H T) : d.op (d.inv x) = x :=
  (d.invertible.inverse_apply_eq.mp rfl).symm
@[simp] lemma inv_op (x : H T) : d.inv (d.op x) = x :=
  d.invertible.inverse_apply_eq.mpr rfl

lemma op_input (u : D T) :
    ⇑(d.op (d.frame.input u)) =ᵐ[volume.restrict (region (some T))] d.L u.val :=
  (CylBase.op_ae d.frame d.coeff.d d.coeff.e d.coeff.j d.coeff.k d.coeff.m u).trans
    (EventuallyEq.of_eq (d.expression (c2 u.good.smooth)))

lemma op_l2 (u : D T) : L2Cell (some T) (d.L u.val) := (Lp.memLp _).ae_eq (d.op_input u)

lemma symm (x y : H T) : ⟪d.frame.R x,d.op y⟫ = ⟪d.op x,d.frame.R y⟫ := by
  refine d.frame.input_dense.induction_on
    (p:=fun x => ⟪d.frame.R x,d.op y⟫ = ⟪d.op x,d.frame.R y⟫) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  refine d.frame.input_dense.induction_on
    (p:=fun y => ⟪d.frame.R (d.frame.input u),d.op y⟫ = ⟪d.op (d.frame.input u),d.frame.R y⟫) y
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [d.frame.R_input,d.frame.R_input,pair_of_ae (D.ae u) (d.op_input v),
    pair_of_ae (d.op_input u) (D.ae v)]
  exact d.green (c2 u.good.smooth) (c2 v.good.smooth) ⟨d.frame.pos,u.good.period⟩
    ⟨d.frame.pos,v.good.period⟩ u.good.l2 (v.good.form d.frame.pos) (d.op_l2 u) (d.op_l2 v)

lemma value (hf : ContDiff ℝ 2 f) (hp : Period f T) (hi : L2Cell (some T) f)
    (hx : ⇑(d.op x) =ᵐ[volume.restrict (region (some T))] d.L f) :
    (d.frame.B x:Field) = f := by
  let y := hi.toLp f
  have he : ∀ z, ⟪d.frame.R x,d.op z⟫ = ⟪y,d.op z⟫ := by
    intro z
    refine d.frame.input_dense.induction_on
      (p:=fun z => ⟪d.frame.R x,d.op z⟫ = ⟪y,d.op z⟫) z
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u
    rw [d.symm,d.frame.R_input,pair_of_ae hx (D.ae u),
      pair_of_ae (show ⇑y =ᵐ[_] f from hi.coeFn_toLp) (d.op_input u)]
    exact (d.green hf (c2 u.good.smooth) ⟨d.frame.pos,hp⟩ ⟨d.frame.pos,u.good.period⟩
      hi (u.good.form d.frame.pos) ((Lp.memLp _).ae_eq hx) (d.op_l2 u)).symm
  have hz : d.frame.R x = y := d.frame.ext_inner fun u => by
    simpa only [d.op_inv] using he (d.inv (d.frame.input u))
  have hr := d.frame.R_ae x
  rw [hz] at hr
  apply sub_eq_zero.mp
  have ha : Allowed (some T) ((d.frame.B x:Field)-f) :=
    ⟨d.frame.pos,congrArg₂ (·-·) (d.frame.period x) hp⟩
  refine ha.eq_zero ((d.frame.B x).continuous.sub hf.continuous) ?_
  filter_upwards [hr.symm.trans hi.coeFn_toLp] with p he using sub_eq_zero.mpr he

end System

end Tangential.CylForm
