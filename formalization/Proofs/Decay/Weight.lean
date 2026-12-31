module
public import Proofs.Decay.Truncate

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Arc
variable {g : Geometry}

structure Weight (g : Geometry) where
  f : Field
  smooth : ContDiffOn ℝ ∞ f g.closed
  boundary : Neumann g.Ω f
  a : ℝ
  pos : 0 < a
  lower : ∀ x ∈ g.closed, a*g.distCurve x ≤ |f x|
  upper : ∀ x ∈ g.closed, |f x| ≤ |g.q x|
  K : ℝ
  large : 1 ≤ K
  bound : ∀ x ∈ g.Ω, |lap f x| + |Barrier.gradSq f x| ≤ K

lemma weight (hg : g.Admissible) : Nonempty (Weight g) := by
  have hc := hg.compact.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=g.Ω))
  obtain ⟨r,hr,hb⟩ := Barrier.compact_positive hc
    (hg.smooth_q.continuousOn.abs.mono frontier_subset_closure)
    (fun x hx => abs_pos.mpr (fun h => hx.2
      (hg.isOpen.interior_eq.symm ▸ hg.inside ⟨hx.1,h⟩)))
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  obtain ⟨hs,hd,hv⟩ := cutoff_integral b
  let f := length b ∘ g.q
  have hsm : ContDiffOn ℝ ∞ f g.closed := hs.comp_contDiffOn hg.smooth_q
  have hn : Neumann g.Ω f := by
    intro x hx φ _
    have he : b (g.q x) = 0 :=
      b.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hb x hx)
    have ht := (hd (g.q x)).comp_hasFDerivWithinAt x
      (hg.smooth_q.differentiableOn (by simp) x hx.1).hasFDerivWithinAt
    unfold f
    erw [ht.fderivWithin ((domain hg).unique _ hx.1),he,zero_smul]
    rfl
  obtain ⟨c,hc',hl⟩ := distance_lower hg
  obtain ⟨D,hD,hD'⟩ := distance_bound hg
  obtain ⟨M,hM⟩ := Barrier.bound_lap (domain hg) hsm
  obtain ⟨P,hP⟩ := Barrier.bound_speed (domain hg) hsm
  refine ⟨⟨f,hsm,hn,min c (b.rIn/D),lt_min hc' (div_pos b.rIn_pos hD),?_,
    fun x _ => (hv (g.q x)).2,max 1 (M+P),le_max_left ..,fun x hx =>
      (add_le_add (hM x hx) (hP x hx)).trans (le_max_right ..)⟩⟩
  intro x hx
  apply le_trans _ (hv _).1
  refine le_min ?_ ((mul_le_mul_of_nonneg_right (min_le_left ..)
    (hg.frame.distance_nonneg _)).trans (hl x hx))
  have hu := mul_le_mul (min_le_right c (b.rIn/D)) (hD' x hx)
    (hg.frame.distance_nonneg x) (div_pos b.rIn_pos hD).le
  rwa [div_mul_cancel₀ _ hD.ne'] at hu

end Tangential.Wall.Decay
