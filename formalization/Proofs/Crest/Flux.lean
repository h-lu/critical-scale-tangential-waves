module
public import Proofs.Crest.Log

/-! A Gaussian flux for the logarithmic derivative of the curvature. Its correction cancels the quadratic term. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Mixture

def beta (w : ℝ) := w/4 + 1/(4*w)
def current (k : Line) (w : ℝ) : Line := fun s => rho w s * (logD k s + beta w * s)
def change (k : Line) (w : ℝ) : Line := fun s =>
  rho w s * (logDD k s + beta w - w*s*(logD k s + beta w*s))
def major (f k : Line) (w : ℝ) : Line := fun s =>
  (beta w + 2*f 0 - rate k 0)*rho w s - 2*f 0*(rho w s*gaussian (rate f 0) s)

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma current_D (w s : ℝ) : HasDerivAt (current k w) (change k w s) s := by
  refine ((rho_deriv w s).fun_mul ((h.log_D s).fun_add
    ((hasDerivAt_id' s).const_mul (beta w)))).congr_deriv ?_
  rw [change]
  ring

lemma current_int {w : ℝ} (hw : 0 < w) : Integrable (current k w) := by
  have hh : NormalBound (liftLine (rate k)) :=
    NormalBound.bounded ((rate_cont h.kc h.kp).comp continuous_fst)
      (B:=rate k 0) (fun p => (abs_of_pos (h.b_pos p.1)).trans_le (h.b_bound _))
  have hb := (((NormalBound.const (-1)).mul NormalBound.fst).mul hh).add
    ((NormalBound.const (beta w)).mul NormalBound.fst)
  have hi := ((rho_decay hw).mul hb).slice 0
  unfold current
  simpa only [h.log_eq,Pi.mul_apply,Pi.add_apply,liftLine,neg_one_mul] using hi

lemma change_cont (w : ℝ) : Continuous (change k w) := by
  have hc : Continuous (logD k) := continuous_iff_continuousAt.mpr fun s => (h.log_D s).continuousAt
  have hh : ContDiff ℝ ∞ (deriv k) := (show ContDiff ℝ (∞+1) k by simpa using h.kc.smooth).deriv'
  have hd : Continuous (logDD k) :=
    ((hh.continuous_deriv (by simp)).div h.kc.smooth.continuous
      (fun s => (h.kp s).ne')).sub (hc.pow 2)
  have hr : Continuous (rho w) := continuous_iff_continuousAt.mpr fun s => (rho_deriv w s).continuousAt
  exact hr.mul ((hd.add continuous_const).sub
    ((continuous_const.mul continuous_id').mul (hc.add (continuous_const.mul continuous_id'))))

lemma change_le {w : ℝ} (hw : 0 < w) (s : ℝ) : change k w s ≤ major f k w s := by
  have hb : 1/4 - w * beta w = -(w/2)^2 := by unfold beta; field_simp; ring
  have he : logDD k s + beta w - w*s*(logD k s + beta w*s) ≤
      beta w + 2*f 0 - rate k 0 - 2*f 0*gaussian (rate f 0) s := by
    linarith only [h.log_upper s,congrArg (s^2 * ·) hb,sq_nonneg (logD k s + w/2*s)]
  rw [change,major]
  linarith only [mul_le_mul_of_nonneg_left he (rho_pos hw s).le]

lemma change_lower {w : ℝ} (hw : 0 < w) (s : ℝ) :
    rho w s * (beta w - rate k 0 - w*beta w*s^2) ≤ change k w s := by
  rw [change,h.log_eq]
  apply mul_le_mul_of_nonneg_left _ (rho_pos hw s).le
  linarith only [h.log_lower s,mul_nonneg (mul_nonneg hw.le (sq_nonneg s)) (h.b_pos s).le]

end Law
end Tangential.Crest
