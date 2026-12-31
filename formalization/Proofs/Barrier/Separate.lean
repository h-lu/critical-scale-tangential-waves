module
public import Proofs.Barrier.Closed

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {f : Field} {d : ℝ}

lemma compact_positive {K : Set Pt} {w : Field} (hc : IsCompact K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, r ≤ w x := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn h hw
  exact ⟨w x,hp _ hx,fun _ hz => hm hz⟩

lemma separate (hg : g.Admissible) (hf : Sign g.Ω f)
    (hs : ∀ z, z ∈ g.Ω ↔ f z < 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ p ∈ g.Ω, |g.q p| ≤ d →
      128*d^3 ≤ gradSq g.q p ∧ f p ≤ -d := by
  have hc := speed_cont (domain hg) hg.smooth_q
  have hq := hg.smooth_q.continuousOn.abs
  obtain ⟨r,hr,h₁⟩ := compact_positive hg.compact (hq.add hc) (by
    intro p hp
    by_cases hz : g.q p = 0
    · obtain ⟨y,rfl⟩ := hg.curve_eq ▸ (show p ∈ g.curve from ⟨hp,hz⟩)
      rw [Pi.add_apply,speed_eq (domain hg) hg.smooth_q (hg.mem y),gradSq_mag]
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (sq_pos_of_pos (hg.pos y))
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr hz) (by unfold speed; positivity))
  obtain ⟨t,ht,h₂⟩ := compact_positive hg.compact (hq.sub hf.smooth.continuous.continuousOn) (by
    intro p hp
    exact sub_pos.mpr (by
      by_cases hz : g.q p = 0
      · exact ((hs p).mp (hg.inside ⟨hp,hz⟩)).trans_le (abs_nonneg _)
      exact (hf.cl _ hp).trans_lt (abs_pos.mpr hz)))
  let d := min 1 (min (r/129) (t/2))
  have hd : 0 < d := by unfold d;positivity
  have hu : d ≤ 1 := min_le_left _ _
  have hv : d ≤ r/129 := (min_le_right _ _).trans (min_le_left ..)
  have hw : d ≤ t/2 := (min_le_right _ _).trans (min_le_right ..)
  refine ⟨d,hd,hu,fun p hp h => ?_⟩
  have he := h₁ p (subset_closure hp)
  change r ≤ |g.q p| + speed g.Ω g.q p at he
  rw [speed_eq (domain hg) hg.smooth_q hp] at he
  have hb : t ≤ |g.q p| - f p := h₂ p (subset_closure hp)
  have hl : d^3 ≤ d := pow_le_of_le_one hd.le hu (by decide)
  constructor <;> linarith only [he,hb,hv,hw,hl,h]

lemma out_cont {S : Set Pt} (ho : Domain S) (hf : Sign S f) {u : Field}
    (hu : ContDiffOn ℝ ∞ u (closure S)) :
    ContinuousOn (fun x => Iteration.Out S u x f) (closure S) := by
  have hh : Continuous (grad f) := continuous_iff_continuousAt.mpr fun _ =>
    (grad_smooth_at hf.smooth.contDiffAt).continuousAt
  exact (hu.continuousOn_fderivWithin ho.unique (by simp)).clm_apply hh.continuousOn

lemma wall_factor (hg : g.Admissible) (hf : Sign g.Ω f)
    (he : ∀ x ∈ frontier g.Ω, Defines g.Ω x f) (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ frontier g.Ω,
      |Iteration.Out g.Ω g.p x f| + |Iteration.Out g.Ω g.q x f| <
        (K * (d/4)) * Iteration.Out g.Ω f x f := by
  have hk := hg.compact.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s:=g.Ω))
  have h₁ := out_cont (domain hg) hf hg.smooth_p
  have h₂ := out_cont (domain hg) hf hg.smooth_q
  have h₃ := out_cont (domain hg) hf hf.smooth.contDiffOn
  have hp (x) (hx : x ∈ frontier g.Ω) : 0 < d/4 * Iteration.Out g.Ω f x f := by
    have hh := defining_inward (he x hx)
    rw [map_neg,neg_lt_zero] at hh
    unfold Iteration.Out
    rw [((defining_deriv (he x hx)).hasFDerivAt.hasFDerivWithinAt).fderivWithin
      ((domain hg).unique _ hx.1)]
    exact mul_pos (by positivity) hh
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (((h₁.abs.add h₂.abs).mono frontier_subset_closure).div
      ((continuousOn_const (c:=d/4)).mul (h₃.mono frontier_subset_closure))
      (fun x hx => (hp x hx).ne'))
  refine ⟨|B|+1,by linarith [abs_nonneg B],fun x hx => ?_⟩
  rw [mul_assoc]
  exact (div_lt_iff₀ (hp _ hx)).mp ((le_abs_self _).trans_lt ((hB _ hx).trans_lt
    (by linarith only [le_abs_self B])))

end Tangential.Wall.Barrier
