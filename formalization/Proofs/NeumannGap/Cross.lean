module
public import Proofs.NeumannGap.Exclude

/-! From a reversed change of sign to a critical point of the Wronskian. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {f g k : Line} {x y r : ℝ}

lemma crossing (h : Regular f) (hx : 0 ≤ x) (hxy : x < y) (hp : 0 < f x) (hn : f y < 0) :
    ∃ r, 0 < r ∧ f r = 0 ∧ deriv f r ≤ 0 := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hxy.le h.diff.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f x) from ⟨hn.le,hp.le⟩)
  obtain ⟨r,hr,hz,hg⟩ := first_zero h.diff.continuous hp.ne' ⟨s,hs.1,he⟩
  have ht := sign_constant h.diff.continuous ordConnected_Ico hg (left_mem_Ico.mpr hr) hp
  refine ⟨r,hx.trans_lt hr,hz,?_⟩
  by_contra! hd
  obtain ⟨a,b,hr',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {s | 0 < deriv f s} ∈ 𝓝 r from
      (isOpen_lt continuous_const h.d2.continuous).mem_nhds hd)
  have hm := strictMonoOn_of_deriv_pos (convex_Ioo a b) h.diff.continuous.continuousOn
    (fun s hh => hs (interior_subset hh))
  obtain ⟨z,hz',hzr⟩ := exists_between (max_lt hr hr'.1)
  exact (ht z ⟨(max_lt_iff.mp hz').1.le,hzr⟩).not_ge
    ((hm ⟨(max_lt_iff.mp hz').2,hzr.trans hr'.2⟩ hr' hzr).le.trans_eq hz)

lemma anti_fails (hi : Integrable g) (hr : g r ≤ 0) (ha : StrictAntiOn g (Ici r)) : False := by
  have h₁ := (ha ((mem_Ici.mpr le_rfl)) (show r+1 ∈ Ici r by rw [mem_Ici]; linarith) (lt_add_one r)).trans_le hr
  obtain ⟨x,hx,he⟩ := small_tail hi (neg_pos.mpr h₁) (r+1)
  have h₂ := ha (show r+1 ∈ Ici r from (lt_add_one r).le)
    (show x ∈ Ici r from ((lt_add_one r).trans hx).le) hx
  linarith only [h₂,he,neg_le_abs (g x)]

lemma critical (hi : Integrable g) (hc : Continuous g) (hd : Continuous (deriv g))
    (hr : g r ≤ 0) (hn : deriv g r < 0) :
    ∃ b, r < b ∧ deriv g b = 0 ∧ ∀ s ∈ Ioc r b, g s < 0 := by
  have hg : ∃ x, r ≤ x ∧ deriv g x = 0 := by
    by_contra! hz
    have hh := sign_constant hd.neg (S:=Ici r) ordConnected_Ici
      (fun s hs => neg_ne_zero.mpr (hz s hs)) (mem_Ici.mpr le_rfl) (neg_pos.mpr hn)
    exact anti_fails hi hr (strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      (fun s hs => neg_pos.mp (hh s (interior_subset hs))))
  obtain ⟨b,hb,hz,hh⟩ := first_zero hd hn.ne hg
  have hm := sign_constant hd.neg (S:=Ico r b) ordConnected_Ico
    (fun s hs => neg_ne_zero.mpr (hh s hs)) (left_mem_Ico.mpr hb) (neg_pos.mpr hn)
  have ha := strictAntiOn_of_deriv_neg (convex_Icc r b) hc.continuousOn (by
    rw [interior_Icc]; exact fun s hs => neg_pos.mp (hm s ⟨hs.1.le,hs.2⟩))
  exact ⟨b,hb,hz,fun s hs => (ha ⟨le_rfl,hb.le⟩ ⟨hs.1.le,hs.2⟩ hs.1).trans_le hr⟩

end Tangential.NeumannGap

