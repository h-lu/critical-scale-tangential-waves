module
public import Proofs.CylPatch.Read

/-! Identification of the full graph operator on its smooth representatives. -/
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

lemma graph_id (b : Frame c T) (x : H T) :
    x = -(b.component 3 x + b.component 5 x) + (2:ℝ) • weight b x := by
  refine b.input_dense.induction_on
    (p:=fun x => x = -(b.component 3 x + b.component 5 x) + (2:ℝ) • weight b x) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  apply Lp.ext
  exact (b.input_ae u).trans ((Lp.coeFn_add ..).trans
    (((Lp.coeFn_neg ..).trans (((Lp.coeFn_add ..).trans
      ((b.graph_ae u 3).add (b.graph_ae u 5))).neg)).add
        ((Lp.coeFn_smul ..).trans ((weight_ae b u).const_smul (2:ℝ))))).symm

lemma image (hf : Smooth T (b.B x)) :
    ⇑x =ᵐ[μ T] A c.upper (b.B x) := by
  nth_rw 1 [graph_id b x]
  exact (Lp.coeFn_add ..).trans
    (((Lp.coeFn_neg ..).trans (((Lp.coeFn_add ..).trans
      ((components b hf 3 (by decide)).add (components b hf 5 (by decide)))).neg)).add
        ((Lp.coeFn_smul ..).trans ((weight_read b hf).const_smul (2:ℝ))))

lemma op_image (a : Coeff T) (hf : Smooth T (b.B x)) :
    ⇑(a.operator b x) =ᵐ[μ T] expression c a.d a.e a.j a.k a.m (b.B x) :=
  (Lp.coeFn_sub ..).trans (((Lp.coeFn_add ..).trans
    ((image hf).add (Wall.mult_rep a.m (weight_read b hf)))).sub
      ((Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans
        ((Wall.mult_rep a.d (components b hf 3 (by decide))).add
          (Wall.mult_rep a.e (components b hf 5 (by decide))))).add
          (Wall.mult_rep a.j (components b hf 1 (by decide))))).add
        (Wall.mult_rep a.k (components b hf 2 (by decide))))))

lemma Smooth_add (hf : Smooth T f) (hu : Smooth T u) : Smooth T (f+u) :=
  ⟨hf.reg.add hu.reg,congrArg₂ (·+·) hf.per hu.per⟩

lemma Smooth_sub (hf : Smooth T f) (hu : Smooth T u) : Smooth T (f-u) :=
  ⟨hf.reg.sub hu.reg,congrArg₂ (·-·) hf.per hu.per⟩

lemma smooth_expression (a : Coeff T) (hc : c.Lines) (hf : Smooth T f) :
    Smooth T (expression c a.d a.e a.j a.k a.m f) := by
  have hu := (upper hc T).mul hf
  have hl := Smooth_add hf.first.first hf.second.second
  have ha : Smooth T (A c.upper f) := by
    refine ⟨hl.reg.neg.add (hu.reg.const_smul (2:ℝ)),?_⟩
    funext p
    exact congrArg₂ (·+·) (congrArg Neg.neg (congrFun hl.per p))
      (congrArg (fun z : ℝ => (2:ℝ)*z) (congrFun hu.per p))
  exact Smooth_sub (Smooth_add ha (a.hm.mul hu)) <| Smooth_add (Smooth_add
    (Smooth_add (a.hd.mul hf.first.first) (a.he.mul hf.second.second))
      (a.hj.mul hf.first)) (a.hk.mul hf.second)

theorem Solves.classical {a : Coeff T} {ν : SupField} (h : Solves a b ν v x) :
    expression c a.d a.e a.j a.k a.m (b.B x) - (ν:Field) * (b.B x:Field) = v := by
  have hs := Smooth_sub (Smooth_sub (smooth_expression a b.lines h.smooth)
    (h.coefficient.mul h.smooth)) h.source
  apply sub_eq_zero.mp
  apply Allowed.eq_zero (t:=some T) ⟨b.pos,hs.per⟩ hs.reg.continuous
  have he := (Lp.coeFn_sub ..).trans ((op_image a h.smooth).sub (Wall.mult_rep ν (b.R_ae x)))
  filter_upwards [he.symm.trans h.eq] with p hp using sub_eq_zero.mpr hp

end Tangential.CylPatch
