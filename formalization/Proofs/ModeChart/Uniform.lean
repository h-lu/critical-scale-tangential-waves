module
public import Proofs.ModeChart.Local

/-! Uniform inverse estimates for physical balls along the entire arclength cover. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

lemma Lift.mono (h : Lift g p x D) (hle : D ≤ L) : Lift g p x L := by
  obtain ⟨q,hq,hr,hd⟩ := h
  exact ⟨q,hq,hr,hd.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

lemma atlas (hg : g.Admissible) :
    Atlas g (Icc 0 g.ell ×ˢ Icc (-(g.r₀/4)) (g.r₀/4)) := by
  refine (isCompact_Icc.prod isCompact_Icc).induction_on (p:=Atlas g) ?_ ?_ ?_ ?_
  · exact ⟨1,1,one_pos,one_pos,fun p hp => (notMem_empty p hp).elim⟩
  · rintro S T h ⟨δ,D,hδ,hD,ht⟩
    exact ⟨δ,D,hδ,hD,fun p hp => ht p (h hp)⟩
  · rintro S T ⟨δ,D,hδ,hD,hu⟩ ⟨ε,E,hε,hE,hv⟩
    refine ⟨min δ ε,max D E,lt_min hδ hε,hD.trans_le (le_max_left ..),?_⟩
    intro p hp x hx
    rcases hp with h|h
    · exact (hu _ h _ (lt_min_iff.mp hx).1).mono (le_max_left ..)
    exact (hv _ h _ (lt_min_iff.mp hx).2).mono (le_max_right ..)
  intro p hp
  obtain ⟨U,hU,he⟩ := local_inverse hg (p:=p) (abs_le.mpr hp.2)
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,he⟩

lemma full (hg : g.Admissible) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ p : Pt, |p.2| ≤ g.r₀/4 → ∀ x,
      dist x (chart g 1 p) < δ → Lift g p x D := by
  obtain ⟨δ,D,hδ,hD,he⟩ := atlas hg
  refine ⟨δ,D,hδ,hD,?_⟩
  rintro ⟨y,s⟩ hs x hx
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hg.length y 0
  rw [zsmul_eq_mul,zero_add] at hk
  have ha : chart g 1 (y,s) = chart g 1 (y-k*g.ell,s) := orbit hg ⟨k,by ring⟩
  rw [ha] at hx
  obtain ⟨q,hq,hr,hd⟩ := he (y-k*g.ell,s) ⟨Ico_subset_Icc_self hk,abs_le.mp hs⟩ _ hx
  refine ⟨(q.1+k*g.ell,q.2),(orbit hg (h:=1) (s:=q.2)
    (show SameAngle g.ell (q.1+k*g.ell) q.1 from ⟨k,by ring⟩)).trans hq,hr,?_⟩
  rw [ha,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hd
  simpa only [show q.1 + k*g.ell - y = q.1 - (y-k*g.ell) by ring] using hd

def Near (g : Geometry) (h D K : ℝ) := ∀ p : Pt, |h*p.2| ≤ g.r₀/4 → ∀ x,
  dist x (chart g h p) ≤ h*K → ∃ q : Pt, q.2 ∈ core g h ∧ chart g h q = x ∧
    |q.1-p.1| ≤ h*D ∧ |q.2-p.2| ≤ D

lemma near (hg : g.Admissible) (hK : 0 < K) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Near g h D K := by
  obtain ⟨δ,D,hδ,hD,he⟩ := full hg
  refine ⟨D*K,mul_pos hD hK,?_⟩
  filter_upwards [Jet.small_one,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hδ hK))] with h hh hs p hp x hx
  have ht : chart g 1 (p.1,h*p.2) = chart g h p := by simp [chart]
  obtain ⟨q,hq,hr,hd⟩ := he (p.1,h*p.2) hp x (by rw [ht]; exact hx.trans_lt ((lt_div_iff₀ hK).mp hs))
  rw [ht,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hd
  have he' := max_le_iff.mp (hd.trans ((mul_le_mul_of_nonneg_left hx hD.le).trans_eq
    (show D*(h*K) = h*(D*K) by ring)))
  refine ⟨(q.1,q.2/h),?_,?_,he'.1,?_⟩
  · change |h*(q.2/h)| ≤ g.r₀/2
    rw [mul_div_cancel₀ _ hh.1.ne']; exact hr
  · simpa only [chart,mul_div_cancel₀ _ hh.1.ne',one_mul] using hq
  change |q.2/h - p.2| ≤ D*K
  rw [show q.2/h - p.2 = (q.2 - h*p.2)/h by have := hh.1; field_simp,abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1,
    mul_comm (D*K)]
  exact he'.2

end Tangential.ModeChart
