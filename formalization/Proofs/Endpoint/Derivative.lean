module
public import Proofs.Endpoint.Continuous
public import Proofs.Endpoint.Divergence

/-! From the cell frequency derivative to the singular integral along the interface. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {c : Cells} {g : Geometry} {F : ℝ → Field} {P : Line}
variable {z I : ℝ}

def density (g : Geometry) (c : Cells) (I y : ℝ) := -(deriv c.k (g.jy y I) / g.κ y)
def amplitude (g : Geometry) (c : Cells) (z : ℝ) := tau * c.μ * third (g.κ z)

variable (h : g.Admissible) (hc : ActionData c F P)
include h hc

lemma regular : ∀ᶠ I in 𝓝[<] (g.Imax c), Continuous (density g c I) ∧
    ∀ y, 0 ≤ density g c I y := by
  filter_upwards [Ioo_mem_nhdsLT (h.imax_pos hc)] with I hi
  have hj := h.local_action hc (Ioo_subset_Ico_self hi)
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact ((h.K_deriv_cont (p:=(I,y)) (hc.k_analytic _ (hj y))).comp (f:=fun t => (I,t))
      (continuous_const.prodMk continuous_id).continuousAt).neg
  intro y
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hc.k_slope (hj y)).le (h.pos y).le)

omit hc in
lemma periodic (c : Cells) (I : ℝ) : Function.Periodic (density g c I) g.ell := by
  intro y
  simp only [density,Geometry.jy,h.k_period y]

lemma slope : ∀ᶠ I in 𝓝[<] (g.Imax c),
    -deriv (g.D₀ c) I = ∫ y in (0:ℝ)..g.ell, density g c I y := by
  filter_upwards [Ioo_mem_nhdsLT (h.imax_pos hc)] with I hi
  simp only [density,intervalIntegral.integral_neg,(h.D_deriv hc (Ioo_subset_Ico_self hi)).deriv]

lemma minimal (hz : g.J c z = g.Imax c) : Minimum (g.J c) (g.Imax c) z :=
  ⟨h.J_smooth c,hz,h.imax_le hc⟩

omit hc in
lemma gap (c : Cells) (p : Pt) : c.jMax-g.jy p.2 p.1 =
    (g.J c p.2-p.1) / fourThirds (g.κ p.2) := by
  rw [Geometry.jy,Geometry.J,sub_div,mul_div_cancel_right₀ _ (fourThirds_pos (h.pos _)).ne']

lemma relative_limit (hz : g.J c z = g.Imax c) :
    Tendsto (fun p : Pt => g.jy p.2 p.1)
      ((𝓝[<] (g.Imax c)) ×ˢ 𝓝 z) (𝓝[<] c.jMax) := by
  have he : g.jy z (g.Imax c) = c.jMax := by
    rw [Geometry.jy,← hz,Geometry.J,mul_div_cancel_right₀ _ (fourThirds_pos (h.pos z)).ne']
  have hf : Tendsto Prod.fst ((𝓝[<] (g.Imax c)) ×ˢ 𝓝 z) (𝓝[<] (g.Imax c)) := tendsto_fst
  have hu := (hf.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh := (h.continuous_j.tendsto (g.Imax c,z)).comp hu
    rw [show g.jy (g.Imax c,z).2 (g.Imax c,z).1 = c.jMax from he] at hh
    exact hh
  filter_upwards [hf.eventually (Ioo_mem_nhdsLT (h.imax_pos hc))] with p hp
  exact (h.local_action hc (Ioo_subset_Ico_self hp) p.2).2

lemma local_law (hz : g.J c z = g.Imax c) :
    Profile (g.J c) (density g c) (g.Imax c) z (amplitude g c z) := by
  let l := (𝓝[<] (g.Imax c)) ×ˢ 𝓝 z
  let d := fun p : Pt => g.J c p.2-p.1
  let q := fun p : Pt => c.jMax-g.jy p.2 p.1
  let B := fun p : Pt => fourThirds (g.κ p.2)
  have hm := minimal h hc hz
  have hp := h.pos z
  refine ⟨hm,mul_pos (mul_pos tau_pos hc.lines.mu_pos) (third_pos hp),?_,regular h hc⟩
  have hj := relative_limit h hc hz
  have hq : Tendsto q l (𝓝[>] 0) := (distance_limit c.jMax).comp hj
  have hd : Tendsto d l (𝓝[>] 0) := spread hm
  have hb : Tendsto B l (𝓝 (fourThirds (g.κ z))) := (h.fourThirds_cont.tendsto z).comp tendsto_snd
  have ht := (hb.log (fourThirds_pos hp).ne').div_atTop (lag_limit.comp hq)
  have hl : Tendsto (fun p => lag (d p) / lag (q p)) l (𝓝 1) := by
    have ha := ht.const_sub 1
    rw [sub_zero] at ha
    refine ha.congr' ?_
    filter_upwards [hd.eventually self_mem_nhdsWithin,hq.eventually self_mem_nhdsWithin,
      (lag_limit.comp hq).eventually (eventually_gt_atTop 0)] with p h₁ h₂ h₃
    have he : q p / d p = (B p)⁻¹ := by
      change (c.jMax-g.jy p.2 p.1) / d p = _
      rw [gap h]
      change d p / B p / d p = _
      field_simp [(show 0 < d p from h₁).ne']
    rw [lag_ratio h₁ h₂ h₃.ne',he,log_inv,neg_div,sub_eq_add_neg]
    rfl
  have hh : Tendsto (fun p : Pt => third (g.κ p.2)) l (𝓝 (third (g.κ z))) :=
    (h.third_cont.tendsto z).comp tendsto_snd
  have he := (((hc.scaled_k_deriv.comp hj).neg.mul hh).mul (hl.pow 2))
  rw [neg_mul tau,neg_neg,one_pow,mul_one] at he
  refine he.congr' ?_
  filter_upwards [(lag_limit.comp hq).eventually (eventually_gt_atTop 0)] with p h₃
  have hk := h.pos p.2
  have hn := third_pos hk
  have ha : lag (q p) ≠ 0 := h₃.ne'
  change -(deriv c.k (g.jy p.2 p.1) * (q p * lag (q p)^2)) * third (g.κ p.2) *
    (lag (d p) / lag (q p))^2 = -(deriv c.k (g.jy p.2 p.1) / g.κ p.2) * (d p * lag (d p)^2)
  have hq' : q p = d p / (third (g.κ p.2) * g.κ p.2) := by
    rw [← fourThirds_eq hk]; exact gap h c p
  field_simp
  rw [hq']
  field_simp

theorem derivative_limit : Tendsto (deriv (g.D₀ c)) (𝓝[<] (g.Imax c)) atBot := by
  obtain ⟨z,hz⟩ := h.k_min
  have hh := local_law h hc (h.minimum hc hz).symm
  have ht := hh.divergent h.length (periodic h c)
  exact tendsto_neg_atTop_iff.mp (ht.congr' (EventuallyEq.symm (slope h hc)))

end Tangential.PulseEnd
