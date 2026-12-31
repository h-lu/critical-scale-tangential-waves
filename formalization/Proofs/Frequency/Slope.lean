module
public import Proofs.Frequency.Choice

/-! The exact frequency derivative and the change of variable
on the open range. The endpoint at the pulse has frequency zero. -/
public noncomputable section
namespace Tangential.ActionData
open Filter Set
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {H j : ℝ}
variable (h : ActionData c F P)
include h

lemma k_of_stress (hi : H ∈ Ioo 0 c.HStar) : c.k (c.j H) = tau / c.L H := by
  have hd := h.toPeriodData
  rw [h.interior _ (hd.j_interior.mapsTo hi),hd.j_left (Ioo_subset_Icc_self hi)]

lemma k_pos (hj : j ∈ Ioo 0 c.jMax) : 0 < c.k j := by
  rw [h.interior _ hj]
  exact div_pos tau_pos (h.lines.LStar_pos.trans (h.bij.mapsTo (h.j_mem hj)))

lemma k_analytic : AnalyticOnNhd ℝ c.k (Ico 0 c.jMax) := by
  intro j hj
  rcases hj.1.eq_or_lt with he|hp
  · subst j; exact h.localLaw.analytic
  have hi : j ∈ Ioo 0 c.jMax := ⟨hp,hj.2⟩
  have hh := h.j_mem hi
  have ha := (h.analytic _ hh).comp (h.j_inverse hi).1
  refine (analyticAt_const.fun_div (f:=fun _ => tau) ha
    (h.lines.LStar_pos.trans (h.bij.mapsTo hh)).ne').congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
  exact (h.interior y hy).symm

lemma k_deriv (hi : H ∈ Ioo 0 c.HStar) :
    deriv c.k (c.j H) = tau^2 * deriv c.L H / c.L H ^ 3 := by
  have hj := h.j_interior.mapsTo hi
  have ha := (h.k_analytic _ (Ioo_subset_Ico_self hj)).differentiableAt.hasDerivAt
  have hd := ha.comp H (h.j_local hi).2
  have hl := h.lines.LStar_pos.trans (h.bij.mapsTo hi)
  have he := hd.unique (((hasDerivAt_const H tau).div
    (h.analytic H hi).differentiableAt.hasDerivAt hl.ne').congr_of_eventuallyEq
    (f₁:=c.k ∘ c.j) (by
      filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx
      exact h.k_of_stress hx))
  have := tau_pos
  field_simp at he ⊢
  linarith only [he]

lemma k_slope (hj : j ∈ Ico 0 c.jMax) : deriv c.k j < 0 := by
  rcases hj.1.eq_or_lt with he|hp
  · subst j; exact h.localLaw.slope
  obtain ⟨H,hi,rfl⟩ := h.j_interior.surjOn (show j ∈ Ioo 0 c.jMax from ⟨hp,hj.2⟩)
  rw [h.k_deriv hi]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos tau_pos _) (h.slope hi))
    (pow_pos (h.lines.LStar_pos.trans (h.bij.mapsTo hi)) _)

lemma k_limit : Tendsto c.k (𝓝[<] c.jMax) (𝓝 0) := by
  have he := h.toPeriodData.j_max_limit
  have hh := h.toPeriodData.toValleyPath.length_zero
  rw [← h.length_eq] at hh
  refine ((tendsto_const_nhds (x:=tau)).div_atTop (hh.comp he)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h.maximum_pos] with j hj
  exact (h.interior _ hj).symm

lemma k_cont : ContinuousOn c.k (Icc 0 c.jMax) := by
  intro j hj
  rcases hj.2.eq_or_lt with he|hp
  · subst j
    rw [continuousWithinAt_Icc_iff_Iic h.maximum_pos,← insert_Iio]
    apply ContinuousWithinAt.insert
    rw [ContinuousWithinAt,h.end_value]
    exact h.k_limit
  exact (h.k_analytic _ ⟨hj.1,hp⟩).continuousAt.continuousWithinAt

lemma physical (hj : j ∈ Ioo 0 c.jMax) :
    c.LStar < tau / c.k j ∧ c.flux (tau / c.k j) = j := by
  obtain ⟨H,hi,rfl⟩ := h.j_interior.surjOn hj
  rw [h.k_of_stress hi,div_div_cancel₀ tau_pos.ne']
  exact ⟨h.bij.mapsTo hi,(Cells.j_flux hi).symm⟩

omit h in
lemma angular (hj : j ∈ Ioo 0 c.jMax) :
    c.F j = stretch (c.k j)⁻¹ (c.W (tau/c.k j)) := by
  ext p
  simp only [Cells.F,ite_eq_right hj.1.ne',stretch_apply,div_eq_mul_inv,mul_comm]

lemma profile (hj : j ∈ Ioo 0 c.jMax) :
    Core tau (c.F j) ∧ AnglePDE c.upper (c.F j) (c.k j) := by
  have hp := h.k_pos hj
  have hw := h.planar.wave (h.physical hj).1
  have hc : Core tau (c.F j) := by
    rw [angular hj]
    exact (hw.1.core h.lines.isUpper hw.2.2.1).stretch (by rw [div_eq_mul_inv,mul_comm])
  have hd : DeficitPDE c.upper (stretch (c.k j) (c.F j)) := by
    rw [angular hj,stretch_back hp]
    exact hw.1.1
  exact ⟨hc,c2 hc.smooth,hc.period,hc.domain,((stretch_equation_iff hp).mp hd).2⟩

end Tangential.ActionData
