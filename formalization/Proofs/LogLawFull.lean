module
public import Proofs.LogLaw.Log

/-! The period and frequency law including the uniform slope
on the entire half-open action range. -/
public noncomputable section
namespace Tangential
open Set Filter Real
open scoped Topology

namespace ActionData
variable {c : Cells} {F : ℝ → Field} {P : Line} (h : ActionData c F P)
include h

theorem slope_limit : Tendsto (deriv c.k) (𝓝[<] c.jMax) atBot := by
  have hg : Tendsto (fun j => c.jMax-j) (𝓝[<] c.jMax) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,h.j_open.mono fun _ hj => sub_pos.mpr hj.2⟩
    simpa only [sub_self,id_eq] using
      (show Tendsto id (𝓝[<] c.jMax) (𝓝 c.jMax) from nhdsWithin_le_nhds).const_sub c.jMax
  have hl : Tendsto (fun j => 1/(c.jMax-j)) (𝓝[<] c.jMax) atTop := by
    simp only [one_div]; exact hg.inv_tendsto_nhdsGT_zero
  have hd : Tendsto (fun j => (c.jMax-j)*log (1/(c.jMax-j))^2)
      (𝓝[<] c.jMax) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hl
      simpa only [Function.comp_def,one_mul,add_zero,div_one,div_div_eq_mul_div,
        mul_comm (c.jMax-_)] using he
    filter_upwards [h.j_open,PeriodData.log_pos c] with j hj hp
    exact mul_pos (sub_pos.mpr hj.2) (pow_pos hp 2)
  have he := h.scaled_k_deriv.neg_mul_atTop
    (mul_neg_of_neg_of_pos (neg_neg_of_pos tau_pos) h.lines.mu_pos) hd.inv_tendsto_nhdsGT_zero
  apply he.congr'
  filter_upwards [h.j_open,PeriodData.log_pos c] with j hj hp
  exact mul_inv_cancel_right₀ (mul_pos (sub_pos.mpr hj.2) (pow_pos hp 2)).ne' _

theorem uniform : ∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b :=
  h.uniform_of_limit h.slope_limit

theorem frequency : c.FrequencyLaw := h.frequency_law h.uniform

theorem long_period_of_band (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ β : ℝ,
    ¬ IntegerTwist β → let e := twistLevel L β (c.U (c.W L)) 2
                       c.leadingBand L β < 0 ∧ |e / c.leadingBand L β - 1| ≤ ε) :
    c.LongPeriod :=
  ⟨Tail.CQ_pos h.lines h.planar.pulse,h.lines.Mz_pos h.planar.pulse,hb,h.stress_asymptotic,
    h.slope_asymptotic,h.gap,h.log_k,h.log_deriv,h.uniform⟩

end ActionData

theorem Support.period_law : ∃ c : Cells, c.Lines ∧ c.StressFamily ∧ c.FrequencyLaw := by
  obtain ⟨c,F,P,h⟩ := action_data
  exact ⟨c,h.lines,h.stress,h.frequency⟩

end Tangential
