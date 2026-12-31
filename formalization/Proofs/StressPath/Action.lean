module
public import Proofs.StressPath.Small

/-! Strict decrease of the physical action in the stress coordinate,
and identification of its zero endpoint by small waves. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P K : Line} {H T : ℝ} {W : Field}

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma action_wave (hw : Wave c.upper W T) :
    c.actionH F P (c.stress W 0) = sqMass (slab T) (dy W) / tau := by
  obtain ⟨hi,he,ht⟩ := h.all_waves hw
  rw [← h.actionH_eq hi,← he,← ht]

lemma action_slope (hH : H ∈ Ioo 0 c.HStar) : deriv (c.actionH F P) H < 0 := by
  rw [(h.action_analytic hH).2.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (h.waveH hH).1.2.1) tau_pos

lemma action_anti : StrictAntiOn (c.actionH F P) (Ioo 0 c.HStar) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    (fun _ hi => (h.action_analytic hi).1.continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  exact fun _ hi => h.action_slope hi

lemma action_pos (hH : H ∈ Ioo 0 c.HStar) : 0 < c.actionH F P H := by
  obtain ⟨x,hx,hx'⟩ := exists_between hH.2
  have hi : x ∈ Ioo 0 c.HStar := ⟨hH.1.trans hx,hx'⟩
  refine lt_of_le_of_lt ?_ (h.action_anti hH hi hx)
  rw [← h.actionH_eq hi]
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) tau_pos.le

lemma action_small (hk : SmallAction c K) :
    ∀ᶠ j in 𝓝[>] (0:ℝ), ∃ H ∈ Ioo 0 c.HStar, c.actionH F P H = j ∧
      c.lengthH F P H = tau/K j := by
  filter_upwards [hk.waves] with j hj
  obtain ⟨W,hw,he⟩ := hj.2
  obtain ⟨hi,_,ht⟩ := h.all_waves hw
  exact ⟨_,hi,(h.action_wave hw).trans he,ht.symm⟩

lemma action_zero : Tendsto (c.actionH F P) (𝓝[<] c.HStar) (𝓝[>] 0) := by
  have hi : ∀ᶠ x in 𝓝[<] c.HStar, x ∈ Ioo 0 c.HStar := Ioo_mem_nhdsLT h.lines.hStar_pos
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha => hi.mono fun _ hh =>
    ha.trans (h.action_pos hh),fun ε hε => ?_⟩,hi.mono fun _ hh => h.action_pos hh⟩
  obtain ⟨K,hk⟩ := h.lines.small_action
  obtain ⟨j,hj,H,hH,he,_⟩ := ((show ∀ᶠ j in 𝓝[>] (0:ℝ), j ∈ Ioo 0 ε from Ioo_mem_nhdsGT hε).and
    (h.action_small hk)).exists
  filter_upwards [Ioo_mem_nhdsLT hH.2,hi] with x hx hx'
  exact (h.action_anti hH hx' hx.1).trans (he.trans_lt hj.2)

lemma near_line (hk : SmallAction c K) : ∀ᶠ H in 𝓝[<] c.HStar,
    c.lengthH F P H = tau / K (c.actionH F P H) := by
  filter_upwards [h.action_zero.eventually (h.action_small hk),
    Ioo_mem_nhdsLT h.lines.hStar_pos] with H hh hH
  obtain ⟨u,hu,he,he'⟩ := hh
  rwa [h.action_anti.injOn hu hH he] at he'

lemma length_line : Tendsto (c.lengthH F P) (𝓝[<] c.HStar) (𝓝 c.LStar) := by
  obtain ⟨K,hk⟩ := h.lines.small_action
  have ht := (hk.limit.comp h.action_zero).mono_right nhdsWithin_le_nhds
  exact (tendsto_const_nhds.div ht h.lines.kStar_pos.ne').congr' ((h.near_line hk).mono fun _ e => e.symm)

lemma slope_line : ∀ᶠ H in 𝓝[<] c.HStar, deriv (c.lengthH F P) H < 0 := by
  obtain ⟨K,hk⟩ := h.lines.small_action
  obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.near_line hk)
  have ht := h.action_zero.mono_right nhdsWithin_le_nhds
  have hd := hk.analytic.deriv.continuousAt.eventually (gt_mem_nhds hk.slope)
  have hp := hk.analytic.continuousAt.eventually (lt_mem_nhds (hk.value.symm ▸ h.lines.kStar_pos))
  filter_upwards [Ioo_mem_nhdsLT ha,Ioo_mem_nhdsLT h.lines.hStar_pos,ht.eventually hd,
    ht.eventually hp,ht.eventually hk.analytic.eventually_analyticAt] with H hi hH hd' hp' ha'
  have hh : c.lengthH F P =ᶠ[𝓝 H] fun x => tau / K (c.actionH F P x) :=
    by filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx; exact he hx
  have hj := (h.action_analytic hH).1.differentiableAt.hasDerivAt
  have hK := ha'.differentiableAt.hasDerivAt.comp H hj
  have hQ := ((hasDerivAt_const H tau).div hK hp'.ne').congr_of_eventuallyEq hh
  rw [hQ.deriv,zero_mul,zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos tau_pos
    (mul_pos_of_neg_of_neg hd' (h.action_slope hH)))) (sq_pos_of_pos hp')

end ValleyPath
end Tangential
