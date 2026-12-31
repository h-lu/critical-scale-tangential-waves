module
public import Proofs.Galerkin.Strong

/-! A core for the positive operator. On this core we can differentiate and
integrate in the tangential direction before passing to the graph limit. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open MeasureTheory Set Filter
open scoped ContDiff
variable {c : Cells} {T : ℝ} {V : Line} {f g : Field}

lemma A_dy (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) : dy (A V f) = A V (dy f) := by
  have h1 := (contDiff_line hV).differentiable (by simp)
  have h2 := hf.differentiable (by simp)
  have h3 : Differentiable ℝ (lap f) :=
    ((dx_smooth (dx_smooth hf)).add (dy_smooth (dy_smooth hf))).differentiable (by simp)
  have hm := (h1.mul h2).const_smul (2:ℝ)
  have he : dy (-lap f) = -dy (lap f) := by simpa using dy_smul (-1) (lap f)
  rw [A,dy_add h3.neg hm,he,dy_smul,dy_mul h1 h2,dy_line,zero_mul,zero_add,A,lap_dy hf]

structure Regular (V : Line) (T : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  base : Strong V T f
  next : Strong V T (dy f)
  rhs : CellForm (some T) (jet (A V f))

namespace Regular
variable (h : Regular V T f)
include h

omit h in
lemma zero (V : Line) (ht : 0 < T) : Regular V T 0 :=
  ⟨contDiff_const,Strong.zero V ht,by rw [dy_zero]; exact Strong.zero V ht,
    by rw [A_zero]; exact (Strong.zero V ht).form⟩

lemma smul (a : ℝ) : Regular V T (a • f) :=
  ⟨h.smooth.const_smul a,h.base.smul _,by rw [dy_smul]; exact h.next.smul _,
    by rw [A_smul,jet_smul]; exact h.rhs.smul _⟩

lemma diff_A (hV : ContDiff ℝ ∞ V) : Differentiable ℝ (A V f) := by
  have hf := h.smooth
  have hl : ContDiff ℝ ∞ (lap f) := (dx_smooth (dx_smooth hf)).add (dy_smooth (dy_smooth hf))
  exact (hl.neg.add (((contDiff_line hV).mul hf).const_smul (2:ℝ))).differentiable (by simp)

lemma add (hV : ContDiff ℝ ∞ V) (k : Regular V T g) : Regular V T (f+g) :=
  ⟨h.smooth.add k.smooth,h.base.add k.base,
    by rw [dy_add h.base.diff k.base.diff]; exact h.next.add k.next,by
      rw [A_add V h.base.smooth k.base.smooth,jet_add (h.diff_A hV) (k.diff_A hV)]
      exact h.rhs.add k.rhs⟩

lemma sub (hV : ContDiff ℝ ∞ V) (k : Regular V T g) : Regular V T (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add hV (k.smul (-1))

lemma tangential (hV : ContDiff ℝ ∞ V) :
    E V T (dy f) = pair (some T) (K f) (A V f) := by
  have hh := h.rhs.pair.2.mul h.base.yp
  have hi : IntegrableOn (dy (A V f)*dy f) (region (some T)) :=
    h.rhs.pair.2.derL2.integrable_mul h.base.y
  have hj : IntegrableOn (A V f*dy (dy f)) (region (some T)) :=
    h.base.image.integrable_mul h.base.yy
  have he : (∫ x in region (some T), (dy (A V f)*dy f+A V f*dy (dy f)) x) = 0 := hh.y_zero
  rw [integral_add' hi hj,A_dy hV h.smooth] at he
  rw [h.next.value,pair_comm,pair_comm (some T) (K f),K,pair,pair]
  simp only [Pi.mul_apply,Pi.neg_apply,mul_neg,integral_neg] at he ⊢
  exact eq_neg_of_add_eq_zero_left he

end Regular

namespace Frame
variable (b : Frame c T)

lemma regular (i : Index) : Regular c.upper T (b.vec i) := by
  have he := b.mode i.1
  have hV := b.lines.isUpper.confines
  have hm := b.lines.1
  have hq := Angle.test b.pos i.2
  have hs : ContDiff ℝ ∞ (b.vec i) :=
    ((he.smooth hm).comp contDiff_fst).mul (hq.1.comp contDiff_snd)
  have hh := b.strong i
  have hd := dy_smooth hs
  have hy : Allowed (some T) (dy (b.vec i)) := hh.form.pair.2.der
  have ha : L2Cell (some T) (A c.upper (b.vec i)) := by
    rw [b.op]; exact hh.l2.const_smul _
  refine ⟨hs,⟨hh.smooth,hh.form,hh.xx,hh.yy,ha⟩,⟨c2 hd,
    jet_form (hd.of_le (by simp)) hy ?_,?_,?_,?_⟩,?_⟩
  · rw [vec,dy_tensor]
    apply (localized_tensor b.pos (he.decay hV) hq.der).confined
    · rw [dx_tensor]
      exact localized_tensor b.pos (he.first_decay hV hm) hq.der
    rw [dy_tensor]
    exact localized_tensor b.pos (he.decay hV) hq.der.der
  · rw [vec,dy_tensor,dx_tensor,dx_tensor]
    exact (localized_tensor b.pos (he.second_decay hV hm) hq.der).l2
  · rw [vec,dy_tensor,dy_tensor,dy_tensor]
    exact (localized_tensor b.pos (he.decay hV) hq.der.der.der).l2
  · rw [← A_dy b.lines.isUpper.smooth hs,b.op,dy_smul]
    exact hh.form.pair.2.derL2.const_smul _
  rw [b.op,jet_smul]
  exact hh.form.smul _

end Frame
end Tangential.Galerkin

