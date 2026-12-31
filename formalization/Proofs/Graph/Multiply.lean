module
public import Proofs.Graph.Continuous

/-! Continuous multiplication of a bounded field with a mass coordinate.
The induced bilinear map on graph coordinates is symmetric. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped Topology
variable {T : ℝ} {c : Cells}

lemma supField_mul (g : SupField) (x : H T) :
    L2Cell (some T) ((g : Field)*(x : Field)) ∧
    N T ((g : Field)*(x : Field)) ≤ ‖g‖ * ‖x‖ := by
  have h := massNorm_mul (Lp.memLp x) g.continuous (a:=‖g‖) fun p => g.norm_coe_le_norm p
  rw [massNorm_of_ae (x:=x) EventuallyEq.rfl] at h
  exact h

def pointMul (g : SupField) (x : H T) : H T := (supField_mul g x).1.toLp _

lemma pointMul_ae (g : SupField) (x : H T) :
    (pointMul g x : Field) =ᵐ[volume.restrict (region (some T))] (g : Field)*(x : Field) :=
  (supField_mul g x).1.coeFn_toLp

def pointMulLin : SupField →ₗ[ℝ] H T →ₗ[ℝ] H T :=
  LinearMap.mk₂ ℝ pointMul
    (fun g h x => Lp.ext <| (pointMul_ae _ _).trans <|
      (EventuallyEq.of_eq (add_mul (g : Field) (h : Field) (x : Field))).trans
        ((Lp.coeFn_add ..).trans ((pointMul_ae ..).add (pointMul_ae ..))).symm)
    (fun a g x => Lp.ext <| (pointMul_ae _ _).trans <|
      (EventuallyEq.of_eq (smul_mul_assoc a (g : Field) (x : Field))).trans
        ((Lp.coeFn_smul a (pointMul g x)).trans ((pointMul_ae g x).const_smul a)).symm)
    (fun g x y => Lp.ext <| (pointMul_ae _ _).trans <|
      (EventuallyEq.rfl.mul (Lp.coeFn_add ..)).trans <|
      (EventuallyEq.of_eq (mul_add (g : Field) (x : Field) (y : Field))).trans
        ((Lp.coeFn_add ..).trans ((pointMul_ae ..).add (pointMul_ae ..))).symm)
    (fun a g x => Lp.ext <| (pointMul_ae _ _).trans <|
      (EventuallyEq.rfl.mul (Lp.coeFn_smul ..)).trans <|
      (EventuallyEq.of_eq (mul_smul_comm a (g : Field) (x : Field))).trans
        ((Lp.coeFn_smul a (pointMul g x)).trans ((pointMul_ae g x).const_smul a)).symm)

def mult : SupField →L[ℝ] H T →L[ℝ] H T :=
  pointMulLin.mkContinuous₂ 1 fun g x => by
    rw [one_mul]
    exact (massNorm_of_ae (pointMul_ae g x)).symm.le.trans (supField_mul g x).2

namespace Galerkin.Frame
variable (b : Frame c T)

def prod := (mult (T:=T)).bilinearComp b.B b.R

lemma prod_ae (x y : H T) : (b.prod x y : Field) =ᵐ[volume.restrict (region (some T))]
    (b.B x : Field)*(b.B y : Field) :=
  (pointMul_ae (b.B x) (b.R y)).trans (EventuallyEq.rfl.mul (b.R_ae y))

lemma prod_comm (x y : H T) : b.prod x y = b.prod y x :=
  Lp.ext <| (b.prod_ae x y).trans <| (EventuallyEq.of_eq (mul_comm ..)).trans (b.prod_ae ..).symm

lemma prod_compact (x : H T) : IsCompactOperator (b.prod x) :=
  b.compact_R.clm_comp (mult (b.B x))

lemma prod_input (x y : D T) :
    b.prod (b.input x) (b.input y) = D.embed ⟨_,x.good.mul y.good⟩ := by
  apply Lp.ext
  refine (b.prod_ae _ _).trans ?_
  rw [b.B_val,b.B_val]
  exact (D.ae ⟨_,x.good.mul y.good⟩).symm

end Galerkin.Frame
end Tangential

