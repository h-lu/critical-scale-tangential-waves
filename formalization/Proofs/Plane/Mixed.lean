module
public import Proofs.Plane.Deriv

/-! Schwarz symmetry, commutation with the Laplacian and the derivative
order in the R2 definition of mixed. -/
public noncomputable section
namespace Tangential
open scoped ContDiff

variable {f : Field}
lemma c2 (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := hf.of_le (by simp)
lemma dx_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) := contDiff_dx hf (by simp)
lemma dy_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) := contDiff_dy hf (by simp)

lemma fderiv_dx (hf : ContDiff ℝ 2 f) (p v : Pt) :
    fderiv ℝ (dx f) p v = fderiv ℝ (fderiv ℝ f) p v (1,0) := by
  have h : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  rw [show dx f = fun x => fderiv ℝ f x (1,0) from
      funext fun x => dx_eq (hf.differentiable (by decide) x),
    fderiv_clm_apply (h p) (differentiableAt_const _)]
  simp

lemma fderiv_dy (hf : ContDiff ℝ 2 f) (p v : Pt) :
    fderiv ℝ (dy f) p v = fderiv ℝ (fderiv ℝ f) p v (0,1) := by
  have h : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  rw [show dy f = fun x => fderiv ℝ f x (0,1) from
      funext fun x => dy_eq (hf.differentiable (by decide) x),
    fderiv_clm_apply (h p) (differentiableAt_const _)]
  simp

lemma commute (hf : ContDiff ℝ 2 f) : dx (dy f) = dy (dx f) := by
  funext p
  rw [dx_eq (diff_dy hf _),dy_eq (diff_dx hf _),fderiv_dx hf,fderiv_dy hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

lemma lap_dx (hf : ContDiff ℝ ∞ f) : lap (dx f) = dx (lap f) := by
  unfold lap
  rw [dx_add (diff_dx (c2 (dx_smooth hf))) (diff_dy (c2 (dy_smooth hf))),
    commute (c2 (dy_smooth hf)),commute (c2 hf)]
lemma lap_dy (hf : ContDiff ℝ ∞ f) : lap (dy f) = dy (lap f) := by
  unfold lap
  rw [dy_add (diff_dx (c2 (dx_smooth hf))) (diff_dy (c2 (dy_smooth hf))),
    ← commute (c2 (dx_smooth hf)),← commute (c2 hf)]

lemma iter_x (f : Field) (i : ℕ) (p : Pt) :
    (dx^[i] f) p = iteratedDeriv i (fun x => f (x,p.2)) p.1 := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',iteratedDeriv_succ,dx]
    simp only [ih]
lemma iter_y (f : Field) (j : ℕ) (p : Pt) :
    (dy^[j] f) p = iteratedDeriv j (fun y => f (p.1,y)) p.2 := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',iteratedDeriv_succ,dy]
    simp only [ih]

lemma mixed_eq (f : Field) (i j : ℕ) : mixed f i j = dx^[i] (dy^[j] f) := by
  funext p
  simp only [iter_x,iter_y,mixed]

end Tangential

