module
public import Proofs.Galerkin.Frame

/-! Operator-domain calculus on smooth vectors with square integrable derivatives. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped ContDiff

variable {f g : Field} {V : Line} {T : ℝ}

lemma jet_zero : jet 0 = 0 := by simp [jet]
lemma jet_smul (a : ℝ) (f : Field) : jet (a • f) = a • jet f := by simp [jet]
lemma jet_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    jet (f+g) = jet f + jet g := by rw [jet,dx_add hf hg,dy_add hf hg]; rfl
lemma jet_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    jet (f-g) = jet f - jet g := by rw [jet,dx_sub hf hg,dy_sub hf hg]; rfl

namespace Galerkin

lemma A_zero (V : Line) : A V 0 = 0 := by simp [A,lap]
lemma A_smul (V : Line) (a : ℝ) (f : Field) : A V (a • f) = a • A V f := by
  simp only [A,lap_smul,mul_smul_comm,smul_add,smul_neg]
  rw [smul_comm a]
lemma A_add (V : Line) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    A V (f+g) = A V f + A V g := by
  ext x
  simp only [A,Pi.add_apply,Pi.neg_apply,lap_add hf.contDiffAt hg.contDiffAt,
    Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring
lemma K_zero : K 0 = 0 := by simp [K]
lemma K_smul (a : ℝ) (f : Field) : K (a • f) = a • K f := by simp [K]
lemma K_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    K (f+g) = K f + K g := by
  rw [K,dy_add (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    dy_add (diff_dy hf) (diff_dy hg),neg_add,K,K]

structure Strong (V : Line) (T : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  form : CellForm (some T) (jet f)
  xx : L2Cell (some T) (dx (dx f))
  yy : L2Cell (some T) (dy (dy f))
  image : L2Cell (some T) (A V f)

namespace Strong
variable (h : Strong V T f)
include h

lemma allow : Allowed (some T) f := h.form.pair.1.val
lemma l2 : L2Cell (some T) f := h.form.l2
lemma x : L2Cell (some T) (dx f) := h.form.pair.1.derL2
lemma y : L2Cell (some T) (dy f) := h.form.pair.2.derL2
lemma diff : Differentiable ℝ f := h.smooth.differentiable (by decide)

omit h in
lemma zero (V : Line) (ht : 0 < T) : Strong V T 0 := by
  refine ⟨contDiff_const,?_,by rw [dx_zero,dx_zero]; exact MemLp.zero,
    by rw [dy_zero,dy_zero]; exact MemLp.zero,by rw [A_zero]; exact MemLp.zero⟩
  rw [jet_zero]
  exact CellForm.zero (f := 0) ⟨ht,rfl⟩

lemma smul (a : ℝ) : Strong V T (a • f) := by
  refine ⟨h.smooth.const_smul a,?_,?_,?_,?_⟩
  · rw [jet_smul]; exact h.form.smul _
  · rw [dx_smul,dx_smul]; exact h.xx.const_smul _
  · rw [dy_smul,dy_smul]; exact h.yy.const_smul _
  rw [A_smul]; exact h.image.const_smul _

lemma add (k : Strong V T g) : Strong V T (f+g) := by
  refine ⟨h.smooth.add k.smooth,?_,?_,?_,?_⟩
  · rw [jet_add h.diff k.diff]; exact h.form.add k.form
  · rw [dx_add h.diff k.diff,dx_add (diff_dx h.smooth) (diff_dx k.smooth)]
    exact h.xx.add k.xx
  · rw [dy_add h.diff k.diff,dy_add (diff_dy h.smooth) (diff_dy k.smooth)]
    exact h.yy.add k.yy
  rw [A_add V h.smooth k.smooth]; exact h.image.add k.image

lemma sub (k : Strong V T g) : Strong V T (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

lemma xp : FormPartial (some T) (1,0) (dx f) (dx (dx f)) :=
  ⟨partial_x_classical (contDiff_dx h.smooth (by decide)),h.allow.dx,h.allow.dx.dx,h.x,h.xx⟩
lemma yp : FormPartial (some T) (0,1) (dy f) (dy (dy f)) :=
  ⟨partial_y_classical (contDiff_dy h.smooth (by decide)),h.form.pair.2.der,
    h.form.pair.2.der.dy (diff_dy h.smooth),h.y,h.yy⟩

lemma weak {v : Jet} (hv : CellForm (some T) v) :
    energy (some T) (liftLine V) v (jet f) = pair (some T) v.1 (A V f) := by
  have hx := hv.pair.1.mul h.xp
  have hy := hv.pair.2.mul h.yp
  have he : cross (liftLine V) v (jet f) =
      (v.2.1*dx f + v.1*dx (dx f)) + (v.2.2*dy f + v.1*dy (dy f)) +
      v.1 * A V f := by
    funext x
    simp only [cross,jet,A,lap,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [energy,he,integral_add' (hx.derL1.add hy.derL1) (hv.l2.integrable_mul h.image),
    integral_add' hx.derL1 hy.derL1,hx.x_zero,hy.y_zero,zero_add,zero_add,pair]
  rfl

lemma value : E V T f = pair (some T) f (A V f) := by
  rw [E,← energy_self,h.weak h.form]; rfl

end Strong
end Galerkin
end Tangential

