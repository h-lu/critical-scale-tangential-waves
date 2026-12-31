module
public import Proofs.NeumannGap.Energy
public import Proofs.Spectrum.Sequence

/-! The two adjacent sign intervals around a simple downward zero. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {f : Line} {x y t : ℝ}

lemma first_zero (hc : Continuous f) (hx : f x ≠ 0) (hn : ∃ y, x ≤ y ∧ f y = 0) :
    ∃ b, x < b ∧ f b = 0 ∧ ∀ s ∈ Ico x b, f s ≠ 0 := by
  let S := Ici x ∩ f ⁻¹' {0}
  have hm : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage hc)
  have hb : BddBelow S := ⟨x,fun _ ht => ht.1⟩
  have hs : S.Nonempty := hn
  obtain ⟨h₁,h₂⟩ := hm.csInf_mem hs hb
  exact ⟨_,lt_of_le_of_ne h₁ (fun h => hx (by rw [h]; exact h₂)),h₂,
    fun _ hu hz => hu.2.not_ge (csInf_le hb ⟨hu.1,hz⟩)⟩

lemma start_positive (hc : Continuous f) (hx : 0 < x) (hp : 0 < f x) :
    ∃ a, 0 ≤ a ∧ a < x ∧ Boundary f a ∧ ∀ s ∈ Ioc a x, 0 < f s := by
  let S := Icc 0 x ∩ f ⁻¹' {0}
  have hm : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hm.exists_isGreatest hs
    have hax : a < x := lt_of_le_of_ne ha.1.1.2 (by
      intro he
      exact hp.ne' (he ▸ (show f a = 0 from ha.1.2)))
    refine ⟨a,ha.1.1.1,hax,Or.inl ha.1.2,sign_constant hc ordConnected_Ioc ?_ ⟨hax,le_rfl⟩ hp⟩
    exact fun s hy he => hy.1.not_ge (ha.2 ⟨⟨ha.1.1.1.trans hy.1.le,hy.2⟩,he⟩)
  refine ⟨0,le_rfl,hx,Or.inr rfl,sign_constant hc ordConnected_Ioc ?_ ⟨hx,le_rfl⟩ hp⟩
  exact fun s hy he => hs ⟨s,⟨hy.1.le,hy.2⟩,he⟩

lemma flanks (h : Regular f) (ht : 0 < t) (hz : f t = 0) (hd : deriv f t < 0) :
    ∃ x y, x ∈ Ioo 0 t ∧ t < y ∧ (∀ s ∈ Ico x t, 0 < f s) ∧ ∀ s ∈ Ioc t y, f s < 0 := by
  have hh : {s | deriv f s < 0} ∈ 𝓝 t := (isOpen_lt h.d2.continuous continuous_const).mem_nhds hd
  obtain ⟨a,b,ht',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  have hm := strictAntiOn_of_deriv_neg (convex_Ioo a b) h.diff.continuous.continuousOn
    (fun s h => hs (interior_subset h))
  obtain ⟨x,hx,hxt⟩ := exists_between (max_lt ht ht'.1)
  obtain ⟨y,hy,hyb⟩ := exists_between ht'.2
  refine ⟨x,y,⟨(max_lt_iff.mp hx).1,hxt⟩,hy,fun s h => ?_,fun s h => ?_⟩
  · rw [← hz]
    exact hm ⟨(max_lt_iff.mp hx).2.trans_le h.1,h.2.trans ht'.2⟩ ht' h.2
  rw [← hz]
  exact hm ht' ⟨ht'.1.trans h.1,h.2.trans_lt hyb⟩ h.1

lemma left_interval (hc : Continuous f) (hx : x ∈ Ioo 0 t) (hp : ∀ s ∈ Ico x t, 0 < f s) :
    ∃ a, 0 ≤ a ∧ a < t ∧ Boundary f a ∧ ∀ s ∈ Ioo a t, 0 < f s := by
  obtain ⟨a,ha,hab,hb,hh⟩ := start_positive hc hx.1 (hp x ⟨le_rfl,hx.2⟩)
  refine ⟨a,ha,hab.trans hx.2,hb,fun s hs => ?_⟩
  rcases le_total s x with hl|hl
  · exact hh s ⟨hs.1,hl⟩
  exact hp s ⟨hl,hs.2⟩

lemma right_interval (hc : Continuous f) (hy : t < y) (hn : ∀ s ∈ Ioc t y, f s < 0) :
    (∃ b, t < b ∧ f b = 0 ∧ ∀ s ∈ Ioo t b, f s < 0) ∨ (∀ s ∈ Ioi t, f s < 0) := by
  have hp := hn y ⟨hy,le_rfl⟩
  by_cases he : ∃ b, y ≤ b ∧ f b = 0
  · obtain ⟨b,hb,hz,hh⟩ := first_zero hc hp.ne he
    have hn' := sign_constant hc.neg (S:=Ico y b) ordConnected_Ico
      (fun s hs => neg_ne_zero.mpr (hh s hs)) ⟨le_rfl,hb⟩ (neg_pos.mpr hp)
    refine Or.inl ⟨b,hy.trans hb,hz,fun s hs => ?_⟩
    rcases le_total s y with hl|hl
    · exact hn s ⟨hs.1,hl⟩
    exact neg_pos.mp (hn' s ⟨hl,hs.2⟩)
  push Not at he
  have hn' := sign_constant hc.neg (S:=Ici y) ordConnected_Ici
    (fun s hs => neg_ne_zero.mpr (he s hs)) le_rfl (neg_pos.mpr hp)
  refine Or.inr fun s hs => ?_
  rcases le_total s y with hl|hl
  · exact hn s ⟨hs,hl⟩
  exact neg_pos.mp (hn' s hl)

end Tangential.NeumannGap

