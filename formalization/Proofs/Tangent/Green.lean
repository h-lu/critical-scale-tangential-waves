module
public import Proofs.Tangent.Affine

/-! Green identity for the infinitesimal change of length. Only
the projection at the final section is needed. -/
public noncomputable section
namespace Tangential.Tangent
open Set Filter MeasureTheory Real Tail
open scoped Topology
variable {c : Cells} {T M : ℝ} {W v : Field}

lemma Motion.green (h : Motion c T W v) (hc : c.Lines) :
    c.μ*(amp c T*proj c.φplus v (T/2)) + (amp c T*proj c.φplus (dy (dy W)) (T/2))/2 =
      c.μ*proj c.φplus v 0 +
      ∫ z in (0:ℝ)..T/2, exp (c.μ*z)*(2*proj c.φplus (W*field W v T) z) := by
  let D := field W v T
  have hφ := hc.upper_mode.1.decay hc.isUpper.confines
  have ha : Affine T D := h.affine hc
  have hw := h.cell.core hc.isUpper h.period
  have hd := h.chord_field hc
  have he := Tail.green (ν:=c.μ) (g:=fun z => 2*proj c.φplus (W*D) z) (ha.proj_d hφ)
    (fun z => by rw [← ha.equation hc hw hd]; exact ha.second.proj_d hφ z)
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun z =>
      ((ha.mul hw).proj_d hφ z).continuousAt)) 0 (T/2)
  have h₀ : proj c.φplus D 0 = proj c.φplus v 0 := by simp [proj,D,field,physicalVariation,zMul]
  have h₁ : proj c.φplus (dy D) 0 = 0 := by
    simp only [proj,D,hd.even.dy_zero (hd.reg.differentiable (by decide)),zero_mul,integral_zero]
  have h₂ : proj c.φplus D (T/2) = proj c.φplus v (T/2) := by simp only [proj,D,h.at_half]
  have h₃ : proj c.φplus (dy D) (T/2) = -proj c.φplus (dy (dy W)) (T/2)/2 := by
    simp only [proj,D,h.dy_at,div_mul_eq_mul_div,neg_mul,integral_div,integral_neg]
  rw [h₀,h₁,h₂,h₃,mul_zero,exp_zero,one_mul] at he
  rw [he]
  unfold amp
  ring

lemma abs_proj {φ : Line} {f : Field} {z : ℝ} (hφ : Integrable φ) (hf : ∀ s, |f (s,z)| ≤ M) :
    |proj φ f z| ≤ M * ∫ s, |φ s| := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hφ.abs.const_mul M)
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hf s) (abs_nonneg _)

lemma Motion.source_estimate (h : Motion c T W v) (hc : c.Lines)
    {C b : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hw : ∀ p ∈ window T, |W p| ≤ C*exp (-b*|p.2|))
    (hd : Uniform (window T) (field W v T) (M/amp c T)) :
    ‖∫ z in (0:ℝ)..T/2, exp (c.μ*z)*(2*proj c.φplus (W*field W v T) z)‖ ≤
      (2*C*M*(∫ s, |c.φplus s|))*exp (-(min c.μ b)*(T/2))*(T/2) := by
  have ht := half_pos h.wave.2.1
  nth_rw 3 [show T/2 = |T/2-0| by rw [sub_zero,abs_of_pos ht]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  rw [uIoc_of_le ht.le] at hz
  have hi (s : ℝ) : (s,z) ∈ window T := (abs_of_pos hz.1).trans_le hz.2
  have he := abs_proj (f:=W*field W v T) (z:=z) (mode_int hc hc.upper_mode.1)
    (M:=C*exp (-b*z)*(M/amp c T)) (fun s => by
      have hh := hw (s,z) (hi s)
      simp only [abs_of_pos hz.1] at hh
      rw [Pi.mul_apply,abs_mul]
      exact mul_le_mul hh (hd _ (hi s)) (abs_nonneg _) (by positivity))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (exp_pos (c.μ*z)).le).trans
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left c.μ b) (sub_nonneg.mpr hz.2)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right c.μ b) hz.1.le
  have hk : exp (c.μ*z + (-b*z) - c.μ*(T/2)) ≤ exp (-(min c.μ b)*(T/2)) :=
    exp_le_exp.mpr (by linarith only [h₁,h₂])
  rw [exp_sub,exp_add] at hk
  apply le_trans _ (mul_le_mul_of_nonneg_left hk
    (mul_nonneg (show 0 ≤ 2*C*M by positivity) (integral_nonneg fun s => abs_nonneg _)))
  unfold amp
  exact le_of_eq (by ring)

end Tangential.Tangent
