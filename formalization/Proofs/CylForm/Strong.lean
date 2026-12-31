module
public import Proofs.CylForm.Graph

/-! The strong domain and form domain of a smooth element of the graph. -/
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

lemma strong (h : Smooth T (d.frame.B x)) :
    Strong c.upper T (d.frame.B x) := by
  have he (i : Fin 7) (hi : i ≠ 6) :
      L2Cell (some T) (graphData (d.frame.B x) i) :=
    (Lp.memLp _).ae_eq (CylPatch.components d.frame h i hi)
  have hw : L2Cell (some T) (liftLine c.upper * (d.frame.B x:Field)) :=
    (Lp.memLp _).ae_eq (CylPatch.weight_read d.frame h)
  have hv := d.frame.B_l2 x
  refine ⟨c2 h.reg,jet_form (h.reg.of_le (by simp)) ⟨d.frame.pos,h.per⟩
    ⟨⟨hv,he 1 (by decide),he 2 (by decide)⟩,?_⟩,
    he 3 (by decide),he 5 (by decide),(Lp.memLp _).ae_eq (CylPatch.image h)⟩
  have hm : Continuous (fun p => |p.1| * (jet (d.frame.B x)).1 p ^ 2) :=
    continuous_fst.abs.mul (h.reg.continuous.pow 2)
  refine (hw.integrable_mul hv).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [jet,Pi.mul_apply,liftLine,Real.norm_eq_abs,abs_mul,abs_abs,abs_pow,sq_abs,
    mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (d.frame.lines.isUpper.above p.1).le (sq_nonneg _)

lemma image (hf : Smooth T (d.frame.B x)) :
    ⇑(d.op x) =ᵐ[volume.restrict (region (some T))] d.L (d.frame.B x) :=
  (CylPatch.op_image d.coeff hf).trans (EventuallyEq.of_eq (d.expression (c2 hf.reg)))

include d in
lemma xp (hf : Strong c.upper T f) :
    FormPartial (some T) (1,0) (M*dx f) (dx (M*dx f)) := by
  have hm : ContDiff ℝ 1 M := d.smooth.reg.of_le (by simp)
  have hb (v : SupField) : BoundedField v := ⟨‖v‖,fun p _ => v.norm_coe_le_norm p⟩
  rw [dx_mul d.smooth.diff (diff_dx hf.smooth)]
  exact (Multiplier.x (t:=some T) hm ⟨d.frame.pos,d.smooth.per⟩ (d.den_eq ▸ hb d.den)
    (d.first ▸ hb d.coeff.j)).mul hf.xp

include d in
lemma yp (hf : Strong c.upper T f) :
    FormPartial (some T) (0,1) (M⁻¹*dy f) (dy (M⁻¹*dy f)) := by
  have hm : ContDiff ℝ 1 M⁻¹ := d.smooth_inv.reg.of_le (by simp)
  have hb (v : SupField) : BoundedField v := ⟨‖v‖,fun p _ => v.norm_coe_le_norm p⟩
  rw [dy_mul d.smooth_inv.diff (diff_dy hf.smooth)]
  exact (Multiplier.y (t:=some T) hm ⟨d.frame.pos,d.smooth_inv.per⟩ (d.rev_eq ▸ hb d.rev)
    (d.second ▸ hb d.coeff.k)).mul hf.yp

end System

end Tangential.CylForm
