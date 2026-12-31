module
public import Proofs.Crest.Point

/-! Exact differentiation of both dilation quotients, keeping the nonnegative logarithmic-rate correction. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma first (s : ℝ) :
    deriv (dilation f / k) s = s*f s/k s * (point c f k s).R := by
  rw [((h.dil_deriv s).div (h.k_D s) (h.kp s).ne').deriv,h.ode,dilation,(h.f_D s).deriv]
  simp only [Point.R,Point.P,point]
  have := h.fp s
  have := h.kp s
  field_simp
  ring

lemma numerator (s : ℝ) : -Af c.V f (dilation f) s / k s =
    (point c f k s).J * (f s/k s) + 11/4 - s^2*rate k s := by
  rw [Af,h.dil_second,h.ode,(h.k_D s).deriv,dilation]
  simp only [point,Point.J]
  have := h.fp s
  have := h.kp s
  field_simp
  ring

lemma J_deriv (s : ℝ) :
    HasDerivAt (fun t => (point c f k t).J) (s*(point c f k s).base) s := by
  have hv := slope h.lines s
  have hf := h.f_D s
  have he : (fun t => (point c f k t).J) =
      fun t => 2*c.V t + t*deriv c.V t - 5*f t/4 - 1/2 + c.V t/(4*f t) := by
    ext t
    simp only [Point.J,point,(slope h.lines t).deriv,sq,mul_assoc]
  rw [he]
  refine (((((hv.const_mul 2).fun_add ((hasDerivAt_id' s).fun_mul (deriv2 h.lines.V_even s))).fun_sub
    ((hf.const_mul 5).div_const 4)).sub_const (1/2)).fun_add
      (hv.fun_div (hf.const_mul 4) (mul_ne_zero (by norm_num) (h.fp s).ne'))).congr_deriv ?_
  rw [hv.deriv]
  simp only [Point.base,point]
  have := h.fp s
  field_simp
  ring

lemma quotient_D (s : ℝ) :
    HasDerivAt (fun t => f t/k t) (s*(rate k s-rate f s)*(f s/k s)) s := by
  refine ((h.f_D s).fun_div (h.k_D s) (h.kp s).ne').congr_deriv ?_
  have := h.kp s
  field_simp
  ring

lemma second (s : ℝ) :
    deriv (fun t => -Af c.V f (dilation f) t / k t) s =
      s*f s/k s * (point c f k s).D - s^2*deriv (rate k) s := by
  have he : (fun t => -Af c.V f (dilation f) t / k t) =
      (fun t => (point c f k t).J*(f t/k t)+11/4-t^2*rate k t) := funext h.numerator
  have hb := (rate_deriv h.kc (h.kp s)).differentiableAt.hasDerivAt
  rw [he,((((h.J_deriv s).fun_mul (h.quotient_D s)).add_const (11/4)).fun_sub
    (((hasDerivAt_id' s).fun_pow 2).fun_mul hb)).deriv]
  rw [Point.D]
  simp only [show (point c f k s).b = rate k s from rfl,show (point c f k s).a = rate f s from rfl,
    show (point c f k s).c = k s/f s from rfl]
  have := h.kp s
  have := h.fp s
  field_simp
  ring

theorem signs {s : ℝ} (hs : 0 < s) (hr : (point c f k s).R < 0)
    (hd : 0 < (point c f k s).D) :
    deriv (dilation f / k) s < 0 ∧ 0 < deriv (fun t => -Af c.V f (dilation f) t / k t) s := by
  rw [h.first,h.second]
  have hp := div_pos (mul_pos hs (h.fp s)) (h.kp s)
  have hb : deriv (rate k) s ≤ 0 :=
    anti_deriv h.k_rate hs.le (rate_deriv h.kc (h.kp s)).differentiableAt.hasDerivAt
  exact ⟨mul_neg_of_pos_of_neg hp hr,
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hb).trans_lt (mul_pos hp hd))⟩

end Law
end Tangential.Crest
