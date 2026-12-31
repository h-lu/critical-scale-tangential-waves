module
public import Proofs.Boundary.Equation

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt}

/-- Interpolate arbitrary data on finitely many distinct points of the actual domain. -/
lemma interpolate {ι : Type*} [Finite ι] (x : ι → closure S) (hx : Function.Injective x)
    (i : ι) : ∃ f : Space S, f (x i) = 1 ∧ ∀ j, j ≠ i → f (x j) = 0 := by
  classical
  let A := x '' {j | j ≠ i}
  have hA : IsClosed A := ((Set.toFinite _).image x).isClosed
  have hi : x i ∉ A := by
    rintro ⟨j,hj,he⟩
    exact hj (hx he)
  obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed hA isClosed_singleton
    (disjoint_singleton_right.mpr hi)
  exact ⟨f,hg (mem_singleton _),fun j hj => hf (mem_image_of_mem x hj)⟩

lemma Domain.infinite_index (d : Domain S) (hs : S.Nonempty)
    {ι : Type*} (b : HilbertBasis ι ℝ (H S)) : Infinite ι := by
  classical
  obtain ⟨x,hx⟩ := hs
  let : Infinite (↥(closure S)) :=
    (infinite_of_mem_nhds x (mem_of_superset (d.opened.mem_nhds hx) subset_closure)).to_subtype
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  let := FiniteDimensional.of_injective d.includeMass d.injective
  let n := Module.finrank ℝ (Space S)
  let p := fun i : Fin (n+1) => Infinite.natEmbedding (↥(closure S)) i.val
  have hp : Function.Injective p := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  choose f hf using interpolate p hp
  have hi : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g he j
    have ht := DFunLike.congr_fun he (p j)
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.zero_apply] at ht
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ hij => by rw [(hf i).2 j hij.symm,mul_zero]),(hf j).1,mul_one] at ht
    exact ht
  have ht := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at ht
  exact (Nat.not_succ_le_self n) ht

lemma bounded_extension (d : Domain S) {V : Field} (hv : ContinuousOn V (closure S)) :
    ∃ w : SupField, EqOn (w : Field) V (closure S) := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp d.compact
  obtain ⟨w,_,he⟩ := (BoundedContinuousFunction.mkOfCompact
    (restrict hv)).exists_norm_eq_domRestrict_eq_of_closed isClosed_closure
  exact ⟨w,fun x hx => DFunLike.congr_fun he ⟨x,hx⟩⟩

end Tangential.Wall
