module
public import Proofs.Tangent.Derivative

/-! The loss of action near the pulse follows from the exact
first variation and the reciprocal stress slope. -/
public noncomputable section
namespace Tangential.PeriodData
open Set Filter Real Tail
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} (h : PeriodData c F P)
include h

lemma stress_open : ∀ᶠ H in 𝓝[>] (0:ℝ), H ∈ Ioo 0 c.HStar :=
  Ioo_mem_nhdsGT h.lines.hStar_pos

lemma large : Tendsto c.L (𝓝[>] 0) atTop := h.length_eq.symm ▸ h.toValleyPath.length_zero

lemma exp_stress : Tendsto (fun H => exp (c.μ*c.L H)*H) (𝓝[>] 0)
    (𝓝 (2*c.μ^2*c.CQ^2)) := by
  apply (stress_limit (G:=c.WH) h.lines h.planar.pulse (h.stress_open.mono fun _ hx =>
    h.planar.wave (h.bij.mapsTo hx)) h.large).congr'
  filter_upwards [h.stress_open] with H hH
  rw [amp_sq,show c.stress (c.WH H) 0 = H from h.left hH]

lemma small_power (n : ℕ) :
    Tendsto (fun H => H * c.L H ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hp := h.lines.mu_pos
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (h.large.const_mul_atTop hp)
  have he := (h.exp_stress.mul ht).div_const (c.μ^n)
  rw [mul_zero,zero_div] at he
  refine he.congr fun H => ?_
  simp only [Function.comp_apply,exp_neg,mul_pow]
  field_simp

lemma gap_limit : Tendsto (fun H => c.jMax - c.j H) (𝓝[>] 0) (𝓝 0) := by
  have he := h.toValleyPath.action_max h.planar.pulse
  have hk := he.const_sub c.jMax
  rw [sub_self] at hk
  refine hk.congr' ?_
  filter_upwards [h.stress_open] with H hH
  rw [h.j_val hH]

theorem gap :
    EquivalentAt (fun H => c.jMax - c.j H) (fun H => H*c.L H/tau) (𝓝[>] 0) := by
  have hi := h.stress_open
  have h₁ := h.slope_asymptotic.div_atTop h.large
  have hs : Tendsto (fun H => 1+H*deriv c.L H/c.L H) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using h₁.const_add 1
  have hp := hs.eventually (lt_mem_nhds zero_lt_one)
  have ht := tau_pos
  refine ⟨hi.mono fun H hH => (div_pos (mul_pos hH.1
      (h.lines.LStar_pos.trans (h.bij.mapsTo hH))) ht).ne',?_⟩
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f':=fun H => c.L H/tau) (g':=fun H => (c.L H+H*deriv c.L H)/tau)
    ?_ ?_ ?_ h.gap_limit ?_ ?_
  · filter_upwards [hi] with H hH
    simpa only [neg_div,neg_neg] using (h.j_local hH).2.const_sub c.jMax
  · filter_upwards [hi] with H hH
    simpa only [one_mul] using ((hasDerivAt_id' H).fun_mul
      (h.analytic H hH).differentiableAt.hasDerivAt).div_const tau
  · filter_upwards [hi,hp] with H hH hh
    have hl := h.lines.LStar_pos.trans (h.bij.mapsTo hH)
    have he : 0 < c.L H+H*deriv c.L H := by
      have hk := mul_pos hh hl
      rw [add_mul,one_mul,div_mul_cancel₀ _ hl.ne'] at hk
      exact hk
    exact (div_pos he ht).ne'
  · simpa only [pow_one,zero_div] using (h.small_power 1).div_const tau
  have he := hs.inv₀ one_ne_zero
  rw [inv_one] at he
  refine he.congr' ?_
  filter_upwards [hi] with H hH
  have hl := h.lines.LStar_pos.trans (h.bij.mapsTo hH)
  rw [← div_self hl.ne',← add_div,inv_div,div_div_div_cancel_right₀ ht.ne']

end Tangential.PeriodData
