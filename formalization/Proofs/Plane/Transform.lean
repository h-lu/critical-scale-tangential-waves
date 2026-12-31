module
public import Proofs.Plane.Deriv

/-! Tangential translations and isotropic changes of scale. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff
variable {n : ℕ∞ω} {f : Field} {T : ℝ}

@[simp] lemma shift_zero (f : Field) : shift f 0 = f := by ext; simp [shift]

lemma shift_add (f : Field) (a b : ℝ) : shift f (a+b) = shift (shift f b) a := by
  ext; simp [shift,add_assoc]

lemma smooth_shift (hf : ContDiff ℝ n f) (t : ℝ) : ContDiff ℝ n (shift f t) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))

lemma dx_shift (f : Field) (t : ℝ) : dx (shift f t) = shift (dx f) t := rfl

lemma dy_shift (hf : Differentiable ℝ f) (t : ℝ) : dy (shift f t) = shift (dy f) t := by
  funext x
  have h := (slice_y hf (x.1,x.2+t)).comp x.2 ((hasDerivAt_id' _).add_const t)
  rw [mul_one] at h
  exact h.deriv

lemma lap_shift (hf : ContDiff ℝ 2 f) (t : ℝ) : lap (shift f t) = shift (lap f) t := by
  unfold lap
  rw [dy_shift (hf.differentiable (by decide)),dy_shift (diff_dy hf)]
  rfl

lemma Period.dx {f : Field} (h : Period f T) : Period (Tangential.dx f) T :=
  congrArg Tangential.dx h
lemma Period.dy (h : Period f T) (hf : Differentiable ℝ f) : Period (Tangential.dy f) T :=
  (dy_shift hf T).symm.trans (congrArg Tangential.dy h)
lemma Period.shift (h : Period f T) (t : ℝ) : Period (Tangential.shift f t) T := by
  unfold Period
  rw [← shift_add,add_comm,shift_add,show Tangential.shift f T = f from h]

lemma PositiveCell.shift {V : Line} (h : PositiveCell V f) (t : ℝ) :
    PositiveCell V (Tangential.shift f t) := by
  obtain ⟨B,hB⟩ := h.2.1
  refine ⟨⟨smooth_shift h.1.1 t,fun x => ?_⟩,
    ⟨B,fun x _ => hB _ trivial⟩,fun x => h.2.2 _⟩
  rw [lap_shift h.1.1]
  exact h.1.2 _

def dilate (f : Field) (r : ℝ) : Field := fun x => f (r*x.1,r*x.2)

lemma smooth_dilate (hf : ContDiff ℝ n f) (r : ℝ) : ContDiff ℝ n (dilate f r) :=
  hf.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))

lemma dx_dilate (hf : Differentiable ℝ f) (r : ℝ) : dx (dilate f r) = r • dilate (dx f) r := by
  funext x
  have h := (slice_x hf (r*x.1,r*x.2)).comp x.1 ((hasDerivAt_id' _).const_mul r)
  rw [mul_one] at h
  exact h.deriv.trans (mul_comm _ _)

lemma dy_dilate (hf : Differentiable ℝ f) (r : ℝ) : dy (dilate f r) = r • dilate (dy f) r := by
  funext x
  have h := (slice_y hf (r*x.1,r*x.2)).comp x.2 ((hasDerivAt_id' _).const_mul r)
  rw [mul_one] at h
  exact h.deriv.trans (mul_comm _ _)

lemma lap_dilate (hf : ContDiff ℝ 2 f) (r : ℝ) : lap (dilate f r) = r^2 • dilate (lap f) r := by
  unfold lap
  rw [dx_dilate (hf.differentiable (by decide)),dx_smul,dx_dilate (diff_dx hf),
    dy_dilate (hf.differentiable (by decide)),dy_smul,dy_dilate (diff_dy hf),
    smul_smul,smul_smul,← sq,← smul_add]
  rfl

lemma cont_ddx (hf : ContDiff ℝ 2 f) : Continuous (dx (dx f)) :=
  (contDiff_dx (m := 0) (contDiff_dx (m := 1) hf (by decide)) (by decide)).continuous
lemma cont_ddy (hf : ContDiff ℝ 2 f) : Continuous (dy (dy f)) :=
  (contDiff_dy (m := 0) (contDiff_dy (m := 1) hf (by decide)) (by decide)).continuous
lemma cont_lap (hf : ContDiff ℝ 2 f) : Continuous (lap f) :=
  (cont_ddx hf).add (cont_ddy hf)

end Tangential

