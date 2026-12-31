module
public import Proofs.Iteration.Self

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration.Pair
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h : ℝ} (b : Pair g h)


lemma load_bound [CompactSpace (↥(closure g.Ω))] (v w : b.Box) :
    ‖b.load v - b.load w‖ ≤ b.speed * ‖v.val - w.val‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg b.cost.1 (norm_nonneg _))).mpr
  intro p
  obtain ⟨m,hm,he⟩ := b.slope p (b.bounds v p) (b.bounds w p)
  change ‖b.response p (v.val p) - b.response p (w.val p)‖ ≤ _
  rw [he,norm_mul,Real.norm_eq_abs m,abs_of_nonneg hm.1]
  exact mul_le_mul hm.2 ((v.val - w.val).norm_coe_le_norm p) (norm_nonneg _) b.cost.1

lemma contraction [CompactSpace (↥(closure g.Ω))] :
    ContractingWith ⟨b.speed/b.A,div_nonneg b.cost.1 b.Apos.le⟩ b.step := by
  constructor
  · exact (div_lt_one b.Apos).mpr b.cost.2
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (solve b.one b.d (b.load v)) (solve b.one b.d (b.load w)) ≤
    b.speed/b.A * dist v.val w.val
  rw [dist_eq_norm,dist_eq_norm,← map_sub,div_mul_eq_mul_div]
  exact (norm_solve b.one b.d _).trans (div_le_div_of_nonneg_right
    (b.load_bound v w) b.Apos.le)

lemma fixed : ∃ w : b.Box, solve b.one b.d (b.load w) = w.val := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp b.d.compact
  have hc : IsClosed (Icc b.L b.U) := by
    have he : Icc b.L b.U = ⋂ p : closure g.Ω,
        ((ContinuousMap.evalCLM ℝ p) : Space g.Ω →L[ℝ] ℝ) ⁻¹' Icc (b.L p) (b.U p) := by
      ext w
      rw [mem_iInter]
      exact ⟨fun h p => ⟨h.1 p,h.2 p⟩,fun h => ⟨fun p => (h p).1,fun p => (h p).2⟩⟩
    rw [he]
    exact isClosed_iInter fun p => isClosed_Icc.preimage (ContinuousMap.evalCLM ℝ p).continuous
  let : CompleteSpace b.Box := hc.completeSpace_coe
  let : Nonempty b.Box := ⟨b.L,le_rfl,fun p => b.ordered _ p.2⟩
  exact ⟨_,congrArg Subtype.val b.contraction.fixedPoint_isFixedPt⟩

end Tangential.Wall.Iteration.Pair
