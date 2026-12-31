module
public import Proofs.Mixture.Jensen

/-! Comparison with the positive mode on the upper line. The Gaussian
test bounds the first level, in the original variables. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff
variable {b : ℝ} {f : Line}

lemma NormalDecay.limit (hf : NormalDecay (liftLine f)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hf.2 1 one_pos
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simpa only [Real.norm_eq_abs,liftLine,abs_of_nonneg hs,neg_one_mul] using h () (s,0)

lemma gaussian_d (b : ℝ) : deriv (gaussian b) = fun s => -b*s*gaussian b s :=
  funext fun _ => (gaussian_deriv _ _).deriv

lemma gaussian_d2 (b s : ℝ) : HasDerivAt (deriv (gaussian b)) ((b^2*s^2-b)*gaussian b s) s := by
  rw [gaussian_d]
  convert ((hasDerivAt_id' s).const_mul (-b)).fun_mul (gaussian_deriv b s) using 1
  ring

lemma gaussian_limits (hb : 0 < b) :
    Tendsto (gaussian b) atTop (𝓝 0) ∧ Tendsto (deriv (gaussian b)) atTop (𝓝 0) := by
  refine ⟨(gaussian_decay hb).limit,NormalDecay.limit ?_⟩
  rw [gaussian_d]
  exact (gaussian_decay hb).mul_left ((NormalBound.const (-b)).mul NormalBound.fst)

namespace Cells.Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma mode_center : deriv c.φplus 0 = 0 :=
  hc.upper_mode.1.center hc.isUpper.confines (hc.upper_mode.2.2 0).ne'

lemma unscaled_V_upper (s : ℝ) : 2*c.upper s ≤ c.v₀ + (c.v₀/2)^2*s^2 := by
  have h := hc.V_upper (Real.sqrt c.v₀*s)
  have hp := hc.v₀_pos
  rw [V,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hp).ne',mul_pow,
    Real.sq_sqrt hp.le,div_le_iff₀ hp] at h
  linarith only [h]

lemma eigenvalue_le : c.μ^2 ≤ 3*c.v₀/2 := by
  by_contra! ht
  have hp := hc.upper_mode.1
  have hb := half_pos hc.v₀_pos
  let b := c.v₀/2
  have hd (t : ℝ) := wr_deriv (gaussian_deriv b t).differentiableAt
    (hp.du t).differentiableAt (gaussian_d2 b t) (hp.dd t)
  refine rise_impossible (f := wr (gaussian b) c.φplus)
    (g := fun t => (b^2*t^2-b)*gaussian b t*c.φplus t -
      gaussian b t*((2*c.upper t-c.μ^2)*c.φplus t)) hd ?_ ?_
    (wr_lim (gaussian_limits hb) (hp.limits hc.isUpper.confines))
  · simp [wr,hc.mode_center,gaussian_d]
  intro t _
  have hi : 2*c.upper t - c.μ^2 < b^2*t^2-b := by
    unfold b; linarith only [ht,hc.unscaled_V_upper t]
  linarith only [mul_lt_mul_of_pos_right hi
    (mul_pos (gaussian_pos b t) (hc.upper_mode.2.2 t))]

end Cells.Lines
end Tangential

