module
public import Proofs.StressPath.Ends

/-! Stress increases strictly with the minimum Gaussian average
and its range is the entire open stress interval. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {u v H : ℝ}

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma stress_cont : ContinuousOn (c.pathStress F) (Ioo 0 c.lineValue) :=
  fun _ hu => (h.differentials hu).1.continuousAt.continuousWithinAt

lemma stress_inj : InjOn (c.pathStress F) (Ioo 0 c.lineValue) := by
  have he (u v) (hu : 0 < u) (hv : v < c.lineValue) (hlt : u < v)
      (heq : c.pathStress F u = c.pathStress F v) : False := by
    have hi : Icc u v ⊆ Ioo 0 c.lineValue := fun x hx =>
      ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩
    obtain ⟨w,hw,h0⟩ := exists_deriv_eq_zero hlt (h.stress_cont.mono hi) heq
    exact (h.differentials (hi (Ioo_subset_Icc_self hw))).2.2.1 h0
  intro u hu v hv huv
  rcases lt_trichotomy u v with hl|hl|hl
  · exact (he u v hu.1 hv.2 hl huv).elim
  · exact hl
  exact (he v u hv.1 hu.2 hl huv.symm).elim

lemma stress_mono : StrictMonoOn (c.pathStress F) (Ioo 0 c.lineValue) := by
  intro u hu v hv huv
  have ht : Tendsto (c.pathStress F) (𝓝[>] 0) (𝓝 0) := h.zero_limit.snd_nhds
  obtain ⟨w,hw,he⟩ := ((show ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioo 0 u from Ioo_mem_nhdsGT hu.1).and
    (ht.eventually (gt_mem_nhds (h.stress_pos hv)))).exists
  have hi : Icc w u ⊆ Ioo 0 c.lineValue := fun x hx =>
    ⟨hw.1.trans_le hx.1,hx.2.trans_lt hu.2⟩
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hw.2.le (h.stress_cont.mono hi)
    (show c.pathStress F v ∈ Icc _ _ from ⟨he.le,hn⟩)
  exact (hx.2.trans_lt huv).ne (h.stress_inj (hi hx) hv hx')

lemma stress_lt (hu : u ∈ Ioo 0 c.lineValue) : c.pathStress F u < c.HStar := by
  obtain ⟨v,hv,hv'⟩ := exists_between hu.2
  have hi : v ∈ Ioo 0 c.lineValue := ⟨hu.1.trans hv,hv'⟩
  have ht : Tendsto (c.pathStress F) (𝓝[<] c.lineValue) (𝓝 c.HStar) := h.line_limit.snd_nhds
  refine (h.stress_mono hu hi hv).trans_le (ge_of_tendsto ht ?_)
  filter_upwards [Ioo_mem_nhdsLT hv'] with w hw
  exact (h.stress_mono hi ⟨hi.1.trans hw.1,hw.2⟩ hw.1).le

lemma stress_bij : BijOn (c.pathStress F) (Ioo 0 c.lineValue) (Ioo 0 c.HStar) := by
  refine ⟨fun _ hu => ⟨h.stress_pos hu,h.stress_lt hu⟩,h.stress_inj,?_⟩
  intro y hy
  have hl : Tendsto (c.pathStress F) (𝓝[>] 0) (𝓝 0) := h.zero_limit.snd_nhds
  have hr : Tendsto (c.pathStress F) (𝓝[<] c.lineValue) (𝓝 c.HStar) := h.line_limit.snd_nhds
  obtain ⟨u,hu,hu'⟩ := ((hl.eventually (gt_mem_nhds hy.1)).and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 c.lineValue from Ioo_mem_nhdsGT h.lines.lineValue_pos)).exists
  obtain ⟨v,hv,hv'⟩ := ((hr.eventually (lt_mem_nhds hy.2)).and
    (show ∀ᶠ x in 𝓝[<] c.lineValue, x ∈ Ioo 0 c.lineValue from Ioo_mem_nhdsLT h.lines.lineValue_pos)).exists
  exact isPreconnected_Ioo.intermediate_value hu' hv' h.stress_cont ⟨hu.le,hv.le⟩

end ValleyPath
end Tangential
