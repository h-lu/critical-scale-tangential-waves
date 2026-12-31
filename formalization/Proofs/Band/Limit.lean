module
public import Proofs.Band.Projection

/-! Uniform decay of both weighted source integrals after division by
the half-period exponential. No lower bound on the multiplier gap is used. -/
public noncomputable section
namespace Tangential.Band.Family
open Set Filter MeasureTheory Tail Real
open scoped Topology
variable {c : Cells} (r : Family c)

lemma J_zero {ν : ℝ} (hν : ν ≤ c.μ) : Tendsto (r.J ν) atTop (𝓝 0) := by
  obtain ⟨K,b,hK,hb,hs⟩ := r.forcing_bound
  have hμ := r.lines.mu_pos
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Tangent.length_exp_zero (lt_min hμ hb) r.top (K*∫ s, |c.φplus s|))
  filter_upwards [hs] with n hn
  have ht := half_pos (r.wave n).2.1
  rw [J,← intervalIntegral.integral_div]
  conv_rhs => rhs; rw [show r.T n/2 = |r.T n/2-0| by rw [sub_zero,abs_of_pos ht]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  rw [uIoc_of_le ht.le] at hz
  have hi (s : ℝ) : (s,z) ∈ window (r.T n) := (abs_of_pos hz.1).trans_le hz.2
  have he := Tangent.abs_proj (f:=r.S n) (z:=z) (mode_int r.lines r.lines.upper_mode.1)
    (M:=K*exp (-b*z)) fun s => by
      simpa only [abs_of_pos hz.1] using hn (s,z) (hi s)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (r.A_pos n),abs_mul,abs_of_pos (exp_pos _)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    (r.A_pos n).le).trans
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left c.μ b) (sub_nonneg.mpr hz.2)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right c.μ b) hz.1.le
  have hk : exp (ν*z + (-b*z) - c.μ*(r.T n/2)) ≤ exp (-(min c.μ b)*(r.T n/2)) :=
    exp_le_exp.mpr (by linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hν hz.1.le])
  rw [exp_sub,exp_add] at hk
  apply le_trans _ (mul_le_mul_of_nonneg_left hk
    (mul_nonneg hK.le (integral_nonneg fun s => abs_nonneg _)))
  unfold A amp
  exact le_of_eq (by ring)

lemma center_zero : Tendsto (fun n => r.p n 0/r.A n) atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := r.H_bound
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    ((tendsto_const_nhds (x:=M*∫ s, |c.φplus s|)).div_atTop r.growth)
  filter_upwards [hm] with n hn
  rw [Function.comp_apply,abs_div,abs_of_pos (r.A_pos n)]
  refine div_le_div_of_nonneg_right
    (Tangent.abs_proj (mode_int r.lines r.lines.upper_mode.1) (fun s => hn (s,0) ?_)) (r.A_pos n).le
  change |(0:ℝ)| ≤ r.T n/2
  rw [abs_zero]
  exact (half_pos (r.wave n).2.1).le

lemma q_limit : Tendsto (fun n => r.q n (r.T n/2)) atTop (𝓝 (-(c.μ^2*(2*c.CQ)))) := by
  have ha := accel_mode r.lines r.pulse r.waves r.top r.lines.upper_mode.1
    (first_mode r.lines r.pulse r.waves r.top)
  apply ha.neg.congr
  intro n
  simp only [q,H,proj,(r.mode n).test_deriv r.lines (r.twist n),neg_mul,integral_neg]

lemma p_limit : Tendsto (fun n => r.p n (r.T n/2)) atTop (𝓝 (-2*c.μ*c.CQ)) := by
  have hμ := r.lines.mu_pos
  have h₀ := (tendsto_inv_atTop_zero.comp r.growth).pow 2
  simp only [Function.comp_def,show (0:ℝ)^2 = 0 by norm_num] at h₀
  have h₁ := ((r.center_zero.const_mul (2*c.μ)).add (r.J_zero le_rfl)).sub
    (r.J_zero (show -c.μ ≤ c.μ by linarith))
  have h₂ := (h₁.add ((h₀.const_sub 1).mul r.q_limit)).div
    ((h₀.const_add 1).const_mul c.μ) (by positivity)
  rw [show (2*c.μ*0+0-0+(1-0)* -(c.μ^2*(2*c.CQ)))/(c.μ*(1+0)) = -2*c.μ*c.CQ by
    field_simp; ring] at h₂
  exact h₂.congr r.difference

end Tangential.Band.Family
