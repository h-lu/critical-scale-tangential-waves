module
public import Proofs.Crest.Rates
public import Proofs.Data.Decay

/-! The crest energy is strictly decreasing to zero on the positive half-axis. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

def energy (c : Cells) (f : Line) : Line :=
  fun s => deriv f s ^ 2 - c.V s*f s^2 + 2*f s^3/3

lemma deriv2 {f : Line} (h : EvenSmooth f) (s : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s :=
  ((show ContDiff ℝ (∞+1) f by simpa using h.smooth).deriv'.differentiable (by simp) s).hasDerivAt

lemma slope {c : Cells} (hc : c.Lines) (s : ℝ) :
    HasDerivAt c.V (s*c.slopeV s) s := by
  rw [Cells.slopeV,Pi.neg_apply,mul_neg]
  exact hc.V_even.derivative s

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma energy_deriv (s : ℝ) :
    HasDerivAt (energy c f) (2*k s*deriv f s - s*c.slopeV s*f s^2) s := by
  have hf := (h.fc.diff s).hasDerivAt
  have hh := ((deriv2 h.fc s).fun_pow 2).fun_sub ((slope h.lines s).fun_mul (hf.fun_pow 2))
  refine (hh.fun_add (((hf.fun_pow 3).const_mul 2).div_const 3)).congr_deriv ?_
  rw [h.ode]
  norm_num
  ring

lemma Vbound : NormalBound (liftLine c.V) :=
  ⟨(show Axial (liftLine c.V) from h.lines.V_even).smooth.continuous,(h.lines.V_growth 0).2⟩

lemma energy_zero : Tendsto (energy c f) atTop (𝓝 0) := by
  have hv : Tendsto (fun s => c.V s * f s ^ 2) atTop (𝓝 0) :=
    NormalDecay.limit (h.fd.sq.mul_left h.Vbound)
  unfold energy
  simpa using (((h.dd.limit.pow 2).sub hv).add (((h.fd.limit.pow 3).const_mul 2).div_const 3))

lemma energy_pos {s : ℝ} (hs : 0 ≤ s) : 0 < energy c f s := by
  refine strictAnti_tendsto_pos (a:=0) ?_ h.energy_zero _ hs
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun u _ => (h.energy_deriv u).continuousAt.continuousWithinAt) (fun u hu => ?_)
  rw [interior_Ici] at hu
  have hp := mem_Ioi.mp hu
  rw [(h.energy_deriv u).deriv,(h.fc.derivative u).deriv]
  exact sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (h.kp _))
    (neg_lt_zero.mpr (mul_pos hp (h.gp _))))
    (mul_pos (mul_pos hp (h.lines.slopeV_pos _)) (sq_pos_of_pos (h.fp _))))

lemma lower {s : ℝ} (hs : 0 ≤ s) : c.V s - 2*f s/3 < s^2 * rate f s ^ 2 := by
  have he := h.energy_pos hs
  rw [energy,(h.fc.derivative s).deriv,← rate_mul (h.fp s)] at he
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (f s))
  linarith only [he]

lemma height : 3/2 < f 0 := by
  have he := h.lower (le_refl 0)
  rw [h.lines.V_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  linarith only [he]

lemma rate_min : 1/4 < rate f 0 := by linarith only [h.height,h.origin,h.ratio_le 0]

end Law
end Tangential.Crest
