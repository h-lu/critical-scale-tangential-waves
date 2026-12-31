module
public import Proofs.Small.Principal

/-! Spatial reflection on graph and mass coordinates. The rapid
core and the evenness of the prescribed potential give commutation
with the graph isomorphism. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Rates
variable {c : Cells} {f : Field} {T : ℝ}

lemma mirror_eq (f : Field) : mirrorX f = affineX f (-1) 0 := by
  ext p; simp [mirrorX,affineX]

lemma mirror_dx (h : Differentiable ℝ f) : dx (mirrorX f) = mirrorX ((-1:ℝ) • dx f) := by
  rw [mirror_eq,dx_affineX h,mirror_eq]
  rfl

lemma mirror_core (hf : Core T f) : Core T (mirrorX f) := by
  refine ⟨funext fun p => congrFun hf.period (-p.1,p.2),fun n => ?_⟩
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => by rw [mirror_eq]; exact smooth_affineX hf.smooth _ _,fun r hr => ?_⟩
    obtain ⟨C,hC,h⟩ := (hf.high 0).base.2 r hr
    refine ⟨C,hC,fun i p => ?_⟩
    simpa only [mirrorX,abs_neg] using h i (-p.1,p.2)
  | succ n ih =>
    refine ⟨ih hf,?_,ih hf.second⟩
    simp only [mirror_dx hf.diff]
    exact ih (hf.first.smul (-1))

lemma mirror_A (hv : IsUpper c.upper) (hf : Core T f) :
    A c.upper (mirrorX f) = mirrorX (A c.upper f) := by
  have he : dx (dx (mirrorX f)) = mirrorX (dx (dx f)) := by
    rw [mirror_dx hf.diff,mirror_dx (hf.first.smul (-1)).diff,dx_smul,smul_smul,
      neg_mul_neg,one_mul,one_smul]
  ext p
  rw [A,lap,he]
  change -(dx (dx f) (-p.1,p.2) + dy (dy f) (-p.1,p.2)) + 2*(c.upper p.1 * f (-p.1,p.2)) =
    -(dx (dx f) (-p.1,p.2) + dy (dy f) (-p.1,p.2)) + 2*(c.upper (-p.1) * f (-p.1,p.2))
  rw [hv.even]

def flipD : D tau →ₗ[ℝ] D tau where
  toFun x := ⟨_,mirror_core x.good⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (b : Frame c tau)

def flipX (_b : Frame c tau) := (D.embed.comp flipD).extendOfNorm D.embed

lemma flip_embed (x : D tau) : flipX b (D.embed x) = D.embed (flipD x) := by
  refine LinearMap.extendOfNorm_eq (f:=D.embed.comp flipD) (D.embed_dense b) ⟨1,fun y => ?_⟩ x
  rw [one_mul,LinearMap.comp_apply,D.norm,D.norm]
  apply le_of_sq_le_sq _ (massNorm_nonneg _ _)
  rw [massNorm_sq,massNorm_sq]
  exact (pair_mirror tau y.val y.val).le

lemma flip_input (x : D tau) : flipX b (b.input x) = b.input (flipD x) := by
  change flipX b (D.embed (b.opCore x)) = D.embed (b.opCore (flipD x))
  rw [flip_embed]
  exact congrArg D.embed (Subtype.ext (mirror_A (c:=c) b.lines.isUpper x.good).symm)

lemma flip_B (x : Space) : (b.B (flipX b x):Field) = mirrorX (b.B x) := by
  funext p
  refine b.input_dense.induction_on (p:=fun y => b.B (flipX b y) p = b.B y (-p.1,p.2))
    x (isClosed_eq ((b.at_point _).comp (flipX b).continuous) (b.at_point _)) ?_
  intro v
  rw [flip_input,b.B_input,b.B_val]
  rfl

lemma flip_K (x : Space) : b.angularOp (flipX b x) = flipX b (b.angularOp x) := by
  refine b.input_dense.induction_on (p:=fun y => b.angularOp (flipX b y) = flipX b (b.angularOp y))
    x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [flip_input,b.angularOp_input,b.angularOp_input,flip_embed]
  rfl

lemma flip_prod (x y : Space) : b.prod (flipX b x) (flipX b y) = flipX b (b.prod x y) := by
  refine b.input_dense.induction_on (p:=fun z => b.prod (flipX b z) (flipX b y) =
    flipX b (b.prod z y)) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  refine b.input_dense.induction_on (p:=fun z => b.prod (flipX b (b.input v)) (flipX b z) =
    flipX b (b.prod (b.input v) z)) y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [flip_input,flip_input,b.prod_input,b.prod_input,flip_embed]
  rfl

end Tangential.Small
