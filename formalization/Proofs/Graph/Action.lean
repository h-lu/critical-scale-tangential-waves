module
public import Proofs.Graph.Turn

/-! Tangential symmetry acts isometrically on both the mass and the
graph coordinates and commutes with all terms of the equation. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter Set
open scoped RealInnerProductSpace
variable {T : ℝ} {c : Cells}

lemma D.embed_dense (b : Frame c T) : DenseRange (D.embed (T:=T)) :=
  (show Dense (range b.input) from b.input_dense).mono
    (show range b.input ⊆ range D.embed from fun _ ⟨y,hy⟩ => ⟨b.opCore y,hy⟩)

namespace Galerkin.Frame
variable (b : Frame c T) (u : Turn)

def act (_b : Frame c T) (v : Turn) := (D.embed.comp (v.act (T:=T))).extendOfNorm D.embed

lemma act_embed (x : D T) : b.act u (D.embed x) = D.embed (u.act x) := by
  refine LinearMap.extendOfNorm_eq (f:=D.embed.comp u.act) (D.embed_dense b) ⟨1,fun y => ?_⟩ x
  rw [one_mul,LinearMap.comp_apply,D.norm,D.norm]
  apply le_of_sq_le_sq _ (massNorm_nonneg _ _)
  rw [massNorm_sq,massNorm_sq]
  exact (u.pair_eq b.pos y.good y.good).le

lemma act_input (x : D T) : b.act u (b.input x) = b.input (u.act x) := by
  change b.act u (D.embed (b.opCore x)) = D.embed (b.opCore (u.act x))
  rw [b.act_embed]
  exact congrArg D.embed (Subtype.ext (u.operator c.upper x).symm)

lemma act_inner (x y : H T) : ⟪b.act u x,b.act u y⟫ = ⟪x,y⟫ := by
  refine (D.embed_dense b).induction_on (p:=fun z => ⟪b.act u z,b.act u y⟫ = ⟪z,y⟫) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  refine (D.embed_dense b).induction_on
    (p:=fun z => ⟪b.act u (D.embed v),b.act u z⟫ = ⟪D.embed v,z⟫) y
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [b.act_embed,b.act_embed,pair_of_ae (D.ae _) (D.ae _),pair_of_ae (D.ae _) (D.ae _)]
  exact u.pair_eq b.pos v.good w.good

lemma act_norm (x : H T) : ‖b.act u x‖ = ‖x‖ := by
  have he := b.act_inner u x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

lemma act_R (x : H T) : b.R (b.act u x) = b.act u (b.R x) := by
  refine b.input_dense.induction_on (p:=fun y => b.R (b.act u y) = b.act u (b.R y)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [b.act_input,b.R_input,b.R_input,b.act_embed]

lemma act_B (x : H T) : (b.B (b.act u x) : Field) = u.field (b.B x : Field) := by
  funext p
  have hu : Continuous fun y => u.field (b.B y : Field) p := by
    cases u with
    | rotate a => exact b.at_point (p.1,p.2+a)
    | reverse => exact b.at_point (p.1,-1*p.2)
  refine b.input_dense.induction_on (p:=fun y => b.B (b.act u y) p = u.field (b.B y : Field) p)
    x (isClosed_eq ((b.at_point _).comp (b.act u).continuous) hu) ?_
  intro v
  rw [b.act_input,b.B_input,b.B_val]
  rfl

lemma act_angular (x : H T) : b.angularOp (b.act u x) = b.act u (b.angularOp x) := by
  refine b.input_dense.induction_on (p:=fun y => b.angularOp (b.act u y) = b.act u (b.angularOp y)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [b.act_input,b.angularOp_input,b.angularOp_input,b.act_embed]
  exact congrArg D.embed (Subtype.ext (u.ang v))

lemma act_prod (x y : H T) : b.prod (b.act u x) (b.act u y) = b.act u (b.prod x y) := by
  refine b.input_dense.induction_on (p:=fun z => b.prod (b.act u z) (b.act u y) =
    b.act u (b.prod z y)) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  refine b.input_dense.induction_on (p:=fun z => b.prod (b.act u (b.input v)) (b.act u z) =
    b.act u (b.prod (b.input v) z)) y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [b.act_input,b.act_input,b.prod_input,b.prod_input,b.act_embed]
  exact congrArg D.embed (Subtype.ext (u.product _ _).symm)

lemma act_J {w : D T} (hw : u.field w.val = w.val) (y : H T) :
    b.J (b.input w) (b.act u y) = b.act u (b.J (b.input w) y) := by
  have he : u.act w = w := Subtype.ext hw
  rw [J_apply,J_apply,map_sub,map_smul,← b.act_prod,b.act_input,he]

end Galerkin.Frame
end Tangential

