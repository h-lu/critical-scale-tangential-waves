module
public import Proofs.LogLaw.Gap

/-! Conversion from physical period to the logarithm of the reciprocal
action loss. All ratios are taken on the original open intervals. -/
public noncomputable section
namespace Tangential
open Set Filter Real
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line}

namespace PeriodData
variable (h : PeriodData c F P)
include h

lemma log_ratio :
    Tendsto (fun H => log (1/(c.jMax-c.j H))/c.L H) (𝓝[>] 0) (𝓝 c.μ) := by
  have ht := tau_pos
  have hp := h.lines.mu_pos
  have hq := Tail.CQ_pos h.lines h.planar.pulse
  have hh := (h.gap.2.mul h.exp_stress).div_const tau
  have hn : 1*(2*c.μ^2*c.CQ^2)/tau ≠ 0 := by positivity
  have he := (hh.log hn).div_atTop h.large
  have hL : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hs := ((hL.comp h.large).add he).const_sub c.μ
  rw [add_zero,sub_zero] at hs
  apply hs.congr'
  filter_upwards [h.stress_open] with H hH
  have hl := h.lines.LStar_pos.trans (h.bij.mapsTo hH)
  have hd := sub_pos.mpr (h.j_interior.mapsTo hH).2
  have h₀ := hH.1
  simp only [Function.comp_apply]
  rw [show (c.jMax-c.j H)/(H*c.L H/tau)*(exp (c.μ*c.L H)*H)/tau =
    (c.jMax-c.j H)*exp (c.μ*c.L H)/c.L H by field_simp,
    log_div (mul_pos hd (exp_pos _)).ne' hl.ne',log_mul hd.ne' (exp_pos _).ne',
    log_exp,log_div one_ne_zero hd.ne',log_one]
  field_simp
  ring

omit h in
lemma log_pos (c : Cells) : ∀ᶠ j in 𝓝[<] c.jMax, 0 < log (1/(c.jMax-j)) := by
  filter_upwards [Ioo_mem_nhdsLT (show c.jMax-1 < c.jMax by linarith)] with j hj
  exact Real.log_pos ((one_lt_div (sub_pos.mpr hj.2)).mpr (by linarith [hj.1]))

end PeriodData

namespace ActionData
variable (h : ActionData c F P)
include h

lemma j_open : ∀ᶠ j in 𝓝[<] c.jMax, j ∈ Ioo 0 c.jMax := Ioo_mem_nhdsLT h.maximum_pos

lemma along {f : Line} {x : ℝ} (hh : Tendsto (fun H => f (c.j H)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto f (𝓝[<] c.jMax) (𝓝 x) := by
  apply (hh.comp h.j_max_limit).congr'
  filter_upwards [h.j_open] with j hj
  exact congrArg f (h.j_right (Ioo_subset_Icc_self hj))

lemma log_k :
    EquivalentAt c.k (fun j => tau*c.μ/log (1/(c.jMax-j))) (𝓝[<] c.jMax) := by
  have ht := tau_pos
  have hp := h.lines.mu_pos
  refine ⟨(PeriodData.log_pos c).mono fun _ hj => (div_pos (mul_pos ht hp) hj).ne',?_⟩
  apply h.along (f:=fun j => c.k j/(tau*c.μ/log (1/(c.jMax-j))))
  have he := h.log_ratio.div_const c.μ
  rw [div_self hp.ne'] at he
  apply he.congr'
  filter_upwards [h.stress_open] with H hH
  rw [h.k_of_stress hH,div_div_eq_mul_div]
  field_simp

lemma scaled_k_deriv :
    Tendsto (fun j => deriv c.k j*((c.jMax-j)*log (1/(c.jMax-j))^2))
      (𝓝[<] c.jMax) (𝓝 (-tau*c.μ)) := by
  have ht := tau_pos
  have hp := h.lines.mu_pos
  apply h.along (f:=fun j => deriv c.k j*((c.jMax-j)*log (1/(c.jMax-j))^2))
  have he := ((h.slope_asymptotic.mul h.gap.2).mul (h.log_ratio.pow 2)).const_mul tau
  rw [show tau*((-1/c.μ*1)*c.μ^2) = -tau*c.μ by field_simp] at he
  apply he.congr'
  filter_upwards [h.stress_open] with H hH
  have hl := h.lines.LStar_pos.trans (h.bij.mapsTo hH)
  have hh := hH.1
  rw [h.k_deriv hH]
  field_simp

lemma log_deriv :
    EquivalentAt (deriv c.k)
      (fun j => -tau*c.μ/((c.jMax-j)*log (1/(c.jMax-j))^2)) (𝓝[<] c.jMax) := by
  have hn := mul_ne_zero (neg_ne_zero.mpr tau_pos.ne') h.lines.mu_pos.ne'
  refine ⟨?_,?_⟩
  · filter_upwards [h.j_open,PeriodData.log_pos c] with j hj hp
    exact div_ne_zero hn (mul_pos (sub_pos.mpr hj.2) (pow_pos hp 2)).ne'
  have he := h.scaled_k_deriv.div_const (-tau*c.μ)
  rw [div_self hn] at he
  exact he.congr fun j => (div_div_eq_mul_div ..).symm

end ActionData
end Tangential
