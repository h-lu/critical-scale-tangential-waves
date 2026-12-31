module
public import Proofs.CylForm.Strong

/-! The shifted quadratic form on arbitrary weak jets and its Green formula. -/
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

def density (F G : Jet) : Field := fun p =>
  M p * F.2.1 p * G.2.1 p + (M p)⁻¹ * F.2.2 p * G.2.2 p + d.Z p * F.1 p * G.1 p

def B (F G : Jet) := ∫ p in region (some T), d.density F G p

lemma integrable (hF : CellForm (some T) F) (hG : CellForm (some T) G) :
    IntegrableOn (d.density F G) (region (some T)) := by
  have hx := (d.den_l2 hF.pair.1.derL2).integrable_mul hG.pair.1.derL2
  have hy := (d.rev_l2 hF.pair.2.derL2).integrable_mul hG.pair.2.derL2
  have hu : IntegrableOn (fun p => c.upper p.1 * F.1 p * G.1 p) (region (some T)) := by
    have hi := (hF.qpair hG d.frame.lines.1.lift).sub
      ((hF.pair.1.derL2.integrable_mul hG.pair.1.derL2).add
        (hF.pair.2.derL2.integrable_mul hG.pair.2.derL2))
    refine (hi.div_const 2).congr (Eventually.of_forall fun p => ?_)
    simp only [cross,liftLine,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  have hm := hu.bdd_mul (c:=‖d.coeff.m‖) d.coeff.m.continuous.aestronglyMeasurable
    (Eventually.of_forall d.coeff.m.norm_coe_le_norm)
  refine ((hx.add hy).add ((hu.const_mul (2:ℝ)).add hm)).congr
    (Eventually.of_forall fun p => ?_)
  simp only [density,Z,Pi.add_apply,Pi.mul_apply,Pi.inv_apply]
  linear_combination F.1 p * G.1 p * d.potential p

lemma weak (hF : CellForm (some T) F) (hf : Strong c.upper T f)
    (hi : L2Cell (some T) (d.L f)) :
    d.B F (jet f) = pair (some T) F.1 (d.L f) := by
  have hx := hF.pair.1.mul (d.xp hf)
  have hy := hF.pair.2.mul (d.yp hf)
  have he : d.density F (jet f) =
      (F.2.1*(M*dx f) + F.1*dx (M*dx f)) + (F.2.2*(M⁻¹*dy f) + F.1*dy (M⁻¹*dy f)) +
      F.1 * d.L f := by
    funext p
    simp only [density,jet,L,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply]
    ring
  rw [B,he,integral_add' (hx.derL1.add hy.derL1) (hF.l2.integrable_mul hi),
    integral_add' hx.derL1 hy.derL1,hx.x_zero,hy.y_zero,zero_add,zero_add,pair]
  rfl

lemma comm (F G : Jet) : d.B F G = d.B G F := by
  exact integral_congr_ae (Eventually.of_forall fun p => by unfold density; ring)

lemma nonneg (F : Jet) : 0 ≤ d.B F F := by
  apply integral_nonneg
  intro p
  have hm := d.pos p
  have hz : 0 ≤ d.Z p := zero_le_one.trans (d.positive p)
  simp only [density,mul_assoc,← sq]
  positivity

include d in
lemma mass_int (hi : L2Cell (some T) f) :
    IntegrableOn (fun p => M p * f p ^ 2) (region (some T)) := by
  simp only [sq,← mul_assoc]
  exact (d.den_l2 hi).integrable_mul hi

lemma self (hF : CellForm (some T) F) : d.B F F = form T M V F + d.offset * mass T M F := by
  have h : (fun p => M p * (F.2.1 p ^ 2 + F.2.2 p ^ 2 / M p ^ 2 + V p * F.1 p ^ 2)) =
      d.density F F - (fun p => d.offset * (M p * F.1 p ^ 2)) := by
    funext p
    have hm := (d.pos p).ne'
    simp only [density,Z,Pi.sub_apply]
    field_simp
    ring
  have he : IntegrableOn (fun p => d.offset * (M p * F.1 p ^ 2)) (region (some T)) :=
    (d.mass_int hF.l2).const_mul _
  rw [form,h]
  change d.B F F = (∫ p in region (some T),
    (d.density F F - (fun p => d.offset * (M p * F.1 p ^ 2))) p) + d.offset * mass T M F
  rw [integral_sub' (d.integrable hF hF) he,integral_const_mul]
  exact (sub_add_cancel _ _).symm

end System

end Tangential.CylForm
