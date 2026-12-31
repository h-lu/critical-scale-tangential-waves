module
public import Proofs.Period.Stationary

/-! Continue a positive frequency derivative along the stress
interval. An obstruction in a closed band would have a last point
where the derivative vanishes. -/
@[expose] public noncomputable section
namespace Tangential.PeriodLaw
open Set Filter
open scoped Topology
variable {ω : Line} {R x y a b t : ℝ}

structure Rising (ω : Line) (R y b : ℝ) : Prop where
  mem : y ∈ Ioo 0 R
  value : ω y = b
  slope : ∀ t ∈ Ico y R, 0 < deriv ω t

namespace Rising
variable (h : Rising ω R y b) (ha : AnalyticOnNhd ℝ ω (Ioo 0 R))
include h

lemma positive : 0 < deriv ω y := h.slope _ ⟨le_rfl,h.mem.2⟩

include ha
lemma last (hx : x ∈ Ioo 0 y) :
    ∃ u ∈ Ico x y, (u = x ∨ deriv ω u = 0) ∧
      (∀ t ∈ Ioc u y, 0 < deriv ω t) ∧ StrictMonoOn ω (Icc u y) := by
  have hi : Icc x y ⊆ Ioo 0 R := (Icc_subset_Ioo_iff hx.2.le).mpr ⟨hx.1,h.mem.2⟩
  have hc := (ha.deriv.continuousOn.mono hi)
  let S := Icc x y ∩ deriv ω ⁻¹' ({0} : Set ℝ)
  have hs : IsCompact S := (isCompact_Icc (a:=x) (b:=y)).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,hm⟩ := (hs.insert x).exists_isGreatest (insert_nonempty ..)
  have hh : u ∈ Ico x y ∧ (u = x ∨ deriv ω u = 0) := by
    rcases hu with rfl|hu
    · exact ⟨⟨le_rfl,hx.2⟩,.inl rfl⟩
    have he : deriv ω u = 0 := hu.2
    refine ⟨⟨hu.1.1,hu.1.2.lt_of_ne fun e => h.positive.ne' ?_⟩,.inr he⟩
    rwa [← e]
  have hi' : Icc u y ⊆ Icc x y := Icc_subset_Icc_left hh.1.1
  have hp : ∀ t ∈ Ioc u y, 0 < deriv ω t := by
    intro t ht
    by_contra! hn
    have hsub : Icc t y ⊆ Icc x y := Icc_subset_Icc_left (hh.1.1.trans ht.1.le)
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.2 (hc.mono hsub)
      (show (0:ℝ) ∈ Icc _ _ from ⟨hn,h.positive.le⟩)
    exact (ht.1.trans_le hs.1).not_ge (hm (mem_insert_of_mem _ ⟨hsub hs,he⟩))
  refine ⟨u,hh.1,hh.2,hp,strictMonoOn_of_deriv_pos (convex_Icc ..)
    (ha.continuousOn.mono (hi'.trans hi)) ?_⟩
  rw [interior_Icc]
  exact fun _ ht => hp _ ⟨ht.1,ht.2.le⟩

lemma descend {P : ℝ → Prop} (ht : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h0 : 0 < a) (hab : a < b)
    (hreg : ∀ u ∈ Ioc 0 y, MapsTo ω (Icc u y) (Icc a b) → deriv ω u ≠ 0 ∧ P u) :
    ∃ u, Rising ω R u a ∧ P u := by
  obtain ⟨v,hv,hv'⟩ := ((show ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Ioo 0 y from Ioo_mem_nhdsGT h.mem.1).and
    (ht.eventually (gt_mem_nhds h0))).exists
  obtain ⟨u,hu,he,hp,hm⟩ := h.last ha hv
  have hu' := hv.1.trans_le hu.1
  have hi : Icc u y ⊆ Ioo 0 R := (Icc_subset_Ioo_iff hu.2.le).mpr ⟨hu',h.mem.2⟩
  have hl : ω u < a := by
    by_contra! hn
    have hsub : MapsTo ω (Icc u y) (Icc a b) := by
      rw [← h.value]
      exact fun s hs => ⟨hn.trans (hm.monotoneOn (left_mem_Icc.mpr hu.2.le) hs hs.1),
        hm.monotoneOn hs (right_mem_Icc.mpr hu.2.le) hs.2⟩
    rcases he with rfl|he
    · exact hn.not_gt hv'
    exact (hreg u ⟨hu',hu.2.le⟩ hsub).1 he
  obtain ⟨t,ht',he'⟩ := intermediate_value_Icc hu.2.le (ha.continuousOn.mono hi)
    (show a ∈ Icc (ω u) (ω y) from ⟨hl.le,hab.le.trans_eq h.value.symm⟩)
  have hut : u < t := ht'.1.lt_of_ne fun e => hl.ne (e ▸ he')
  have hsub : MapsTo ω (Icc t y) (Icc a b) := by
    rw [← he',← h.value]
    exact fun s hs => ⟨hm.monotoneOn ht' (Icc_subset_Icc_left ht'.1 hs) hs.1,
      hm.monotoneOn (Icc_subset_Icc_left ht'.1 hs) (right_mem_Icc.mpr hu.2.le) hs.2⟩
  refine ⟨t,⟨hi ht',he',fun s hs => ?_⟩,(hreg _ ⟨(hi ht').1,ht'.2⟩ hsub).2⟩
  rcases le_total y s with hh|hh
  · exact h.slope _ ⟨hh,hs.2⟩
  exact hp _ ⟨hut.trans_le hs.1,hh⟩

lemma finish (h0 : ∀ t ∈ Ioo 0 R, 0 < ω t)
    (hreg : ∀ u ∈ Ioc 0 y, MapsTo ω (Icc u y) (Ioc 0 b) → deriv ω u ≠ 0) :
    ∀ t ∈ Ioo 0 R, 0 < deriv ω t := by
  intro t ht
  rcases le_or_gt y t with hy|hy
  · exact h.slope _ ⟨hy,ht.2⟩
  obtain ⟨u,hu,he,hp,hm⟩ := h.last ha ⟨ht.1,hy⟩
  have hi : Icc u y ⊆ Ioo 0 R :=
    (Icc_subset_Ioo_iff hu.2.le).mpr ⟨ht.1.trans_le hu.1,h.mem.2⟩
  have hn := hreg _ ⟨ht.1.trans_le hu.1,hu.2.le⟩ (fun s hs => ⟨h0 _ (hi hs),
    (hm.monotoneOn hs (right_mem_Icc.mpr hu.2.le) hs.2).trans_eq h.value⟩)
  obtain rfl := he.resolve_right hn
  by_contra! hh
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hu.2.le (ha.deriv.continuousOn.mono hi)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hh,h.positive.le⟩)
  rcases hs.1.eq_or_lt with rfl|hl
  · exact hn he
  exact (hp _ ⟨hl,hs.2⟩).ne' he

end Rising
end Tangential.PeriodLaw
