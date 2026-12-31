module
public import Proofs.Lines

/-! Product-coordinate calculus for the elliptic equation. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped ContDiff Topology

variable {f g : Field} {n : ℕ∞ω}

lemma slice_x (hf : Differentiable ℝ f) (x : Pt) :
    HasDerivAt (fun s => f (s,x.2)) (dx f x) x.1 :=
  ((hf.comp (differentiable_id.prodMk (differentiable_const x.2))) x.1).hasDerivAt

lemma slice_y (hf : Differentiable ℝ f) (x : Pt) :
    HasDerivAt (fun s => f (x.1,s)) (dy f x) x.2 :=
  ((hf.comp ((differentiable_const x.1).prodMk differentiable_id)) x.2).hasDerivAt

lemma dx_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (f-g) = dx f - dx g :=
  funext fun x => ((slice_x hf x).sub (slice_x hg x)).deriv

lemma dy_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (f-g) = dy f - dy g :=
  funext fun x => ((slice_y hf x).sub (slice_y hg x)).deriv

lemma dx_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (f+g) = dx f + dx g :=
  funext fun x => ((slice_x hf x).add (slice_x hg x)).deriv
lemma dy_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (f+g) = dy f + dy g :=
  funext fun x => ((slice_y hf x).add (slice_y hg x)).deriv

lemma dx_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (f*g) = dx f * g + f * dx g :=
  funext fun x => ((slice_x hf x).mul (slice_x hg x)).deriv
lemma dy_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (f*g) = dy f * g + f * dy g :=
  funext fun x => ((slice_y hf x).mul (slice_y hg x)).deriv

lemma diff_dx (h : ContDiff ℝ 2 f) : Differentiable ℝ (dx f) :=
  (contDiff_dx (m := 1) h (by decide)).differentiable (by decide)
lemma diff_dy (h : ContDiff ℝ 2 f) : Differentiable ℝ (dy f) :=
  (contDiff_dy (m := 1) h (by decide)).differentiable (by decide)

lemma lap_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : Pt) :
    lap (f*g) p = lap f p * g p + f p * lap g p +
      2 * (dx f p * dx g p + dy f p * dy g p) := by
  have h1 := hf.differentiable (by decide)
  have h2 := hg.differentiable (by decide)
  unfold lap
  rw [dx_mul h1 h2,dy_mul h1 h2,dx_add ((diff_dx hf).mul h2) (h1.mul (diff_dx hg)),
    dy_add ((diff_dy hf).mul h2) (h1.mul (diff_dy hg)),
    dx_mul (diff_dx hf) h2,dx_mul h1 (diff_dx hg),dy_mul (diff_dy hf) h2,dy_mul h1 (diff_dy hg)]
  simp only [Pi.add_apply,Pi.mul_apply]; ring

def swapField (f : Field) : Field := fun x => f (x.2,x.1)
lemma smooth_swap (hf : ContDiff ℝ n f) : ContDiff ℝ n (swapField f) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)
lemma dx_swap (f : Field) : dx (swapField f) = swapField (dy f) := rfl
lemma dy_swap (f : Field) : dy (swapField f) = swapField (dx f) := rfl
lemma lap_swap (f : Field) (x : Pt) : lap (swapField f) x = lap f (x.2,x.1) := by
  unfold lap
  simp only [Pi.add_apply,dx_swap,dy_swap,swapField,add_comm]

def affineX (f : Field) (a b : ℝ) : Field := fun p => f (a*p.1+b,p.2)
lemma smooth_affineX (hf : ContDiff ℝ n f) (a b : ℝ) : ContDiff ℝ n (affineX f a b) :=
  hf.comp (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk contDiff_snd)

lemma dx_affineX (hf : Differentiable ℝ f) (a b : ℝ) :
    dx (affineX f a b) = a • affineX (dx f) a b := by
  funext p
  have h := (slice_x hf (a*p.1+b,p.2)).comp p.1
    (((hasDerivAt_id' p.1).const_mul a).add_const b)
  rw [mul_one] at h
  exact h.deriv.trans (mul_comm _ _)

lemma dy_affineX (f : Field) (a b : ℝ) :
    dy (affineX f a b) = affineX (dy f) a b := rfl

lemma lap_affineX (hf : ContDiff ℝ 2 f) {a : ℝ} (ha : a^2 = 1) (b : ℝ) (p : Pt) :
    lap (affineX f a b) p = lap f (a*p.1+b,p.2) := by
  unfold lap
  rw [dx_affineX (hf.differentiable (by decide)), dx_smul,dx_affineX (diff_dx hf),
    dy_affineX,dy_affineX,smul_smul,← sq,ha,one_smul]
  rfl

end Tangential

