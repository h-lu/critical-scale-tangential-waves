module
public import Proofs.CylBase.Weight

/-! The potential times a function is controlled by its image in the shifted graph norm. -/
@[expose] public noncomputable section
namespace Tangential.CylBase
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

def weightCore (b : Frame c T) : D T →ₗ[ℝ] D T where
  toFun f := ⟨_,f.good.weighted b.lines.isUpper⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def weight (b : Frame c T) := (D.embed.comp (weightCore b)).extendOfNorm b.input

lemma weight_input (b : Frame c T) (f : D T) :
    weight b (b.input f) = D.embed (weightCore b f) := by
  apply LinearMap.extendOfNorm_eq (f:=D.embed.comp (weightCore b)) b.input_dense
  refine ⟨1,fun g => ?_⟩
  rw [one_mul,b.input_norm,LinearMap.comp_apply,D.norm]
  exact g.good.weighted_bound b.lines b.pos

lemma weight_ae (b : Frame c T) (f : D T) :
    ⇑(weight b (b.input f)) =ᵐ[volume.restrict (region (some T))] liftLine c.upper * f.val := by
  rw [weight_input]
  exact D.ae _

def diagonal (b : Frame c T) (m : SupField) : H T →L[ℝ] H T :=
  1 + (Wall.mult m).comp (weight b)

lemma diagonal_apply (b : Frame c T) (m : SupField) (x : H T) :
    diagonal b m x = x + Wall.mult m (weight b x) := rfl

lemma weighted (hc : c.Lines) (ht : 0 < T) (hf : Core T f) (hm : lower c a m) :
    a * N T (liftLine c.upper * f) ^ 2 ≤
      energy (some T) (liftLine c.upper) (jet (liftLine c.upper*f)) (jet f) +
        pair (some T) (liftLine c.upper*f) ((m:Field) * (liftLine c.upper*f)) := by
  have hw := hf.weighted hc.isUpper
  have hi : L2Cell (some T) ((m:Field) * (liftLine c.upper*f)) := Wall.prodL m hw.l2
  have hj := (hw.form ht).qpair (hf.form ht) hc.1.lift
  have hk : IntegrableOn (fun x => (liftLine c.upper*f) x *
      ((m:Field) * (liftLine c.upper*f)) x) (region (some T)) := hw.l2.integrable_mul hi
  rw [massNorm_sq,energy,pair,pair,← integral_const_mul,← integral_add hj hk]
  apply integral_mono ((hw.l2.integrable_mul hw.l2).const_mul _) (hj.add (hw.l2.integrable_mul hi))
  intro p
  have hd : Differentiable ℝ (liftLine c.upper) := hc.1.lift.1.differentiable (by decide)
  simp only [cross,jet,dx_mul hd hf.diff,dy_mul hd hf.diff,dx_line,dy_line,Pi.add_apply,
    Pi.mul_apply,Pi.zero_apply,liftLine]
  exact quadratic (half hc _) (hc.isUpper.slope_one _) (hm p) _ _ _

lemma weighted_input (b : Frame c T) (f : D T) (hm : lower c a m) :
    a * ‖weight b (b.input f)‖ ^ 2 ≤ ⟪weight b (b.input f),diagonal b m (b.input f)⟫ := by
  have he := weighted b.lines b.pos f.good hm
  rw [(f.good.strong b.pos b.lines.isUpper).weak
    ((f.good.weighted b.lines.isUpper).form b.pos)] at he
  rw [diagonal_apply,inner_add_right,pair_of_ae (weight_ae b f) (b.input_ae f),
    pair_of_ae (weight_ae b f) (Wall.mult_rep m (weight_ae b f)),weight_input,D.norm]
  exact he

end Tangential.CylBase
