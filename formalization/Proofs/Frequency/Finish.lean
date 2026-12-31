module
public import Proofs.Frequency.Profiles

/-! Assembly of the action coordinate. It remains to control the
slope at the open pulse endpoint, which is treated by the tail
estimates. -/
public noncomputable section
namespace Tangential.ActionData
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line}
variable (h : ActionData c F P)
include h

theorem profiles : ∃ p : ℝ → Field, AnalyticProfiles p (Ico 0 (Real.sqrt c.jMax)) ∧
    ∀ a ∈ Ico 0 (Real.sqrt c.jMax), p a = c.F (a^2) := by
  obtain ⟨d⟩ := frame h.lines tau_pos
  obtain ⟨p,hp,he⟩ := h.local_profile d
  let q := fun a : ℝ => if a < 0 then p a else c.F (a^2)
  have eq (a : ℝ) (ha : 0 ≤ a) : q a = c.F (a^2) := ite_eq_right ha.not_gt
  have hi (a : ℝ) (ha : 0 < a) (hb : a < Real.sqrt c.jMax) : a^2 ∈ Ioo 0 c.jMax :=
    ⟨pow_pos ha _,(pow_lt_pow_left₀ hb ha.le (by decide : 2 ≠ 0)).trans_eq
      (Real.sq_sqrt h.maximum_pos.le)⟩
  refine ⟨q,analytic_profiles d ?_ ?_,fun a ha => eq a ha.1⟩
  · intro a ha
    rw [eq a ha.1]
    rcases ha.1.eq_or_lt with he|he
    · subst a
      simp only [zero_pow (by decide : 2 ≠ 0),Cells.F]
      exact (h.lines.bottom tau).good
    exact (h.profile (hi a he ha.2)).1
  intro a ha
  rcases ha.1.eq_or_lt with hz|hz
  · subst a
    obtain ⟨S,hS,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    apply hp.congr
    filter_upwards [hS] with y hy
    rcases lt_or_ge y 0 with hl|hl
    · simp only [q,ite_eq_left hl]
    rw [eq y hl,hs ⟨hy,hl⟩]
  have hh := h.profile_analytic d (hi a hz ha.2)
  have hm := hh.comp (x:=a) (f:=fun x : ℝ => x^2) (analyticAt_id.pow 2)
  apply hm.congr
  filter_upwards [lt_mem_nhds hz] with y hy
  simp only [Function.comp_apply,eq y hy.le]

theorem frequency_law
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b) : c.FrequencyLaw := by
  refine ⟨h.bij,fun _ hi => (h.length_inverse hi).1,fun _ ht => h.right ht,
    fun _ hi => ⟨h.slope hi,(h.j_local hi).2,h.k_of_stress hi⟩,h.maximum_pos,
    h.j_cont,h.j_anti,h.j_bij,h.flux_mono,h.flux_bij,h.localLaw.value,h.end_value,
    h.k_cont,h.k_analytic,hb,fun j hj => ?_,h.profiles⟩
  have hp := (h.profile hj).2
  exact ⟨h.k_pos hj,hp.2.1,(h.physical hj).2,hp.2.2.2⟩

theorem uniform_of_limit (he : Tendsto (deriv c.k) (𝓝[<] c.jMax) atBot) :
    ∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b := by
  obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((he.eventually (eventually_le_atBot (-1:ℝ))).and (show ∀ᶠ t in 𝓝[<] c.jMax,
      t ∈ Ioo 0 c.jMax from Ioo_mem_nhdsLT h.maximum_pos))
  obtain ⟨s,hs,hs'⟩ := exists_between ha
  have hp := (hh (show s ∈ Ioo a c.jMax from ⟨hs,hs'⟩)).2.1
  have hsub : Icc 0 s ⊆ Ico 0 c.jMax := fun _ ht => ⟨ht.1,ht.2.trans_lt hs'⟩
  have hc : ContinuousOn (deriv c.k) (Icc 0 s) := fun x hx =>
    (h.k_analytic _ (hsub hx)).deriv.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hp.le⟩ hc
  refine ⟨min 1 (-deriv c.k x),lt_min one_pos (neg_pos.mpr (h.k_slope (hsub hx))),fun j hj => ?_⟩
  rcases le_or_gt j s with hj'|hj'
  · exact (hm (show j ∈ Icc 0 s from ⟨hj.1,hj'⟩)).trans
      (le_neg.mpr (min_le_right _ _))
  exact (hh (show j ∈ Ioo a c.jMax from ⟨hs.trans hj',hj.2⟩)).1.trans
    (neg_le_neg (min_le_left ..))

end Tangential.ActionData
