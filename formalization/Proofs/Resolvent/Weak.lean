module
public import Proofs.Resolvent.Closed

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma separable (S : Set Pt) : TopologicalSpace.SeparableSpace (graph S) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (H S) := Lp.SecondCountableTopology
  let : SecondCountableTopology (WithLp 2 (H S × H S)) := WithLp.secondCountableTopology _ _ _
  let : SecondCountableTopology (Triple S) := WithLp.secondCountableTopology _ _ _
  let : SecondCountableTopology (graph S) := inferInstance
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

lemma weak_subseq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {x : ℕ → E} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ y : E, ‖y‖ ≤ 1 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ L : E →L[ℝ] ℝ, Tendsto (fun i => L (x (σ i))) atTop (𝓝 (L y)) := by
  let d := InnerProductSpace.toDual ℝ E
  let a := fun n => StrongDual.toWeakDual (d (x n))
  have hb (i : ℕ) : WeakDual.toStrongDual (a i) ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    change d (x i) ∈ _
    rw [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
    exact hx i
  obtain ⟨v,hv,σ,hσ,ht⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 1 (x:=a) hb
  let y := d.symm (WeakDual.toStrongDual v)
  refine ⟨y,?_,σ,hσ,fun L => ?_⟩
  · rw [mem_preimage,Metric.mem_closedBall,dist_zero_right] at hv
    simpa only [y,LinearIsometryEquiv.norm_map] using hv
  let z := d.symm L
  have h := ((WeakDual.eval_continuous z).tendsto v).comp ht
  have he : ∀ u : E, d u z = L u := fun u => by
    rw [InnerProductSpace.toDual_apply_apply,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change Tendsto (fun i => d (x (σ i)) z) atTop (𝓝 (WeakDual.toStrongDual v z)) at h
  have he' : WeakDual.toStrongDual v z = L y := by
    rw [← he y,show d y = WeakDual.toStrongDual v from d.apply_symm_apply _]
  simpa only [he,he'] using h

end Tangential.Wall
