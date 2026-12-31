module
public import Proofs.Frequency.Data

/-! Action and flux including both endpoints. The integral over
the physical strip agrees with the analytic coordinate action. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {H j T : ℝ}

lemma Cells.j_zero (c : Cells) : c.j 0 = c.jMax := by simp [j]

lemma Cells.j_flux (hi : H ∈ Ioo 0 c.HStar) : c.j H = c.flux (c.L H) := by
  simp [Cells.j,hi.1.ne',hi.2.ne]

namespace PeriodData
variable (h : PeriodData c F P)
include h

lemma maximum_pos : 0 < c.jMax := h.lines.jMax_pos h.planar.pulse
lemma j_end : c.j c.HStar = 0 := by simp [Cells.j,h.lines.hStar_pos.ne']

lemma j_val (hi : H ∈ Ioo 0 c.HStar) : c.j H = c.actionH F P H := by
  rw [Cells.j_flux hi]
  change sqMass (slab (c.L H)) (dy (c.WH H)) / tau = _
  rw [h.wh hi,h.length_eq,h.toValleyPath.actionH_eq hi]

lemma j_local (hi : H ∈ Ioo 0 c.HStar) :
    AnalyticAt ℝ c.j H ∧ HasDerivAt c.j (-c.L H/tau) H := by
  have he : c.j =ᶠ[𝓝 H] c.actionH F P :=
    (isOpen_Ioo.eventually_mem hi).mono fun _ hx => h.j_val hx
  have hh := h.toValleyPath.action_analytic hi
  rw [h.length_eq]
  exact ⟨hh.1.congr he.symm,hh.2.congr_of_eventuallyEq he⟩

lemma j_cont : ContinuousOn c.j (Icc 0 c.HStar) := by
  intro H hH
  rcases hH.1.eq_or_lt with h0|h0
  · subst H
    have he : ContinuousWithinAt c.j (Ioi 0) 0 := by
      rw [ContinuousWithinAt,c.j_zero]
      refine (h.toValleyPath.action_max h.planar.pulse).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h.lines.hStar_pos] with x hx
      exact (h.j_val hx).symm
    rw [continuousWithinAt_Icc_iff_Ici h.lines.hStar_pos,← insert_Ioi]
    exact he.insert
  rcases hH.2.eq_or_lt with h1|h1
  · subst H
    have he : ContinuousWithinAt c.j (Iio c.HStar) c.HStar := by
      rw [ContinuousWithinAt,h.j_end]
      refine (h.toValleyPath.action_zero.mono_right nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h.lines.hStar_pos] with x hx
      exact (h.j_val hx).symm
    rw [continuousWithinAt_Icc_iff_Iic h.lines.hStar_pos,← insert_Iio]
    exact he.insert
  exact (h.j_local ⟨h0,h1⟩).1.continuousAt.continuousWithinAt

lemma j_anti : StrictAntiOn c.j (Icc 0 c.HStar) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) h.j_cont
  rw [interior_Icc]
  intro H hi
  rw [(h.j_local hi).2.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (h.lines.LStar_pos.trans (h.bij.mapsTo hi))) tau_pos

lemma j_bij : BijOn c.j (Icc 0 c.HStar) (Icc 0 c.jMax) := by
  nth_rw 2 [← h.j_end]
  rw [← c.j_zero]
  exact ⟨h.j_anti.antitoneOn.mapsTo_Icc,h.j_anti.injOn,
    intermediate_value_Icc' h.lines.hStar_pos.le h.j_cont⟩

lemma j_interior : BijOn c.j (Ioo 0 c.HStar) (Ioo 0 c.jMax) := by
  have ht := h.j_anti.mapsTo_Ioo
  rw [h.j_end,c.j_zero] at ht
  refine ⟨ht,h.j_anti.injOn.mono Ioo_subset_Icc_self,fun y hy => ?_⟩
  obtain ⟨x,hx,hxy⟩ := h.j_bij.surjOn (Ioo_subset_Icc_self hy)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,hxy⟩
  · rintro rfl
    exact hy.2.ne (hxy.symm.trans c.j_zero)
  rintro rfl
  exact hy.1.ne (h.j_end.symm.trans hxy)

lemma flux_mono : StrictMonoOn c.flux (Ioi c.LStar) := by
  intro x hx y hy hxy
  obtain ⟨s,hs,rfl⟩ := h.bij.surjOn hx
  obtain ⟨t,ht,rfl⟩ := h.bij.surjOn hy
  have ha : StrictAntiOn c.L (Ioo 0 c.HStar) := by
    rw [h.length_eq]; exact h.toValleyPath.period_anti
  rw [← Cells.j_flux hs,← Cells.j_flux ht]
  exact h.j_anti (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
    (lt_of_not_ge fun hn => hxy.not_ge (ha.antitoneOn hs ht hn))

lemma flux_bij : BijOn c.flux (Ioi c.LStar) (Ioo 0 c.jMax) := by
  refine ⟨fun x hx => ?_,h.flux_mono.injOn,fun y hy => ?_⟩
  · obtain ⟨s,hs,rfl⟩ := h.bij.surjOn hx
    rw [← Cells.j_flux hs]
    exact h.j_interior.mapsTo hs
  obtain ⟨s,hs,he⟩ := h.j_interior.surjOn hy
  exact ⟨_,h.bij.mapsTo hs,(Cells.j_flux hs).symm.trans he⟩

end PeriodData
end Tangential
