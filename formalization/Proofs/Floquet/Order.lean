module
public import Proofs.Floquet.Operator

/-! Enumeration with repetitions. The auxiliary order is used only
to break ties inside the finite eigenspaces. -/
public noncomputable section
namespace Tangential.Floquet
open Set Filter Galerkin WithLp
open scoped InnerProductSpace Topology

lemma enumeration {ι : Type*} [Infinite ι] (l : ι → ℝ) (hf : ∀ C, {i | l i ≤ C}.Finite) :
    ∃ e : ℕ ≃ ι, Monotone (fun i => l (e i)) ∧ Tendsto (fun i => l (e i)) atTop atTop := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let S := fun i => {j | l j < l i ∨ (l j = l i ∧ j ≤ i)}
  have hs (i) : (S i).Finite := (hf _).subset (fun _ h => h.elim LT.lt.le fun h => h.1.le)
  let r := fun i => (S i).ncard
  have hl {i j} (h : l i < l j ∨ l i = l j ∧ i < j) : r i < r j := by
    apply ncard_lt_ncard _ (hs j)
    constructor
    · intro k hk
      change l k < l j ∨ l k = l j ∧ k ≤ j
      rcases h with hi|⟨hi,hij⟩
      · exact Or.inl (lt_of_le_of_lt (hk.elim LT.lt.le fun h => h.1.le) hi)
      rcases hk with hk|⟨hk,hki⟩
      · exact Or.inl (hk.trans_eq hi)
      exact Or.inr ⟨hk.trans hi,hki.trans hij.le⟩
    intro hn
    have hk := hn (show j ∈ S j from Or.inr ⟨rfl,le_rfl⟩)
    rcases h with h|⟨h,h'⟩
    · exact h.not_ge (hk.elim LT.lt.le fun h => h.1.le)
    exact h'.not_ge ((hk.resolve_left (not_lt.mpr h.le)).2)
  have hi : Function.Injective r := by
    intro i j he
    have hh : l i = l j := le_antisymm
      (le_of_not_gt fun h => (hl (.inl h)).ne he.symm)
      (le_of_not_gt fun h => (hl (.inl h)).ne he)
    exact le_antisymm (le_of_not_gt fun h => (hl (.inr ⟨hh.symm,h⟩)).ne he.symm)
      (le_of_not_gt fun h => (hl (.inr ⟨hh,h⟩)).ne he)
  let e := Equiv.ofInjective r hi
  let : Infinite (range r) := Infinite.of_injective e e.injective
  let q := Nat.Subtype.orderIsoOfNat (range r)
  let p := q.toEquiv.trans e.symm
  have hp (i) : r (p i) = (q i).val := congrArg Subtype.val (e.apply_symm_apply (q i))
  refine ⟨p,?_,?_⟩
  · intro i j hij
    have h : r (p i) ≤ r (p j) := by rw [hp,hp]; exact q.monotone hij
    exact le_of_not_gt fun he => h.not_gt (hl (.inl he))
  rw [tendsto_atTop]
  intro C
  obtain ⟨N,hN⟩ := ((hf C).preimage p.injective.injOn).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact le_of_not_gt fun h => hn.not_ge (hN (show n ∈ p ⁻¹' {i | l i ≤ C} from h.le))

lemma reorder {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (b : HilbertBasis ι ℂ E) (e : ℕ ≃ ι) :
    ∃ B : HilbertBasis ℕ ℂ E, ∀ i, B i = b (e i) := by
  have ho := b.orthonormal.comp e e.injective
  have hz : ⊤ ≤ (Submodule.span ℂ (range (b ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp,b.dense_span]
  exact ⟨HilbertBasis.mk ho hz,by
    rw [HilbertBasis.coe_mk]; exact fun _ => rfl⟩

lemma infinite_index {T : ℝ} {c : Cells} (b : Frame c T) {ι : Type*}
    (e : HilbertBasis ι ℂ (Space T)) : Infinite ι := by
  classical
  obtain ⟨B,_⟩ := b.basis.hilbert
  have ho : Orthonormal ℂ (fun i => complexificationOfRealₗᵢ (H T) (B i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_complexificationOfRealₗᵢ,(orthonormal_iff_ite.mp B.orthonormal) i j]
    split <;> simp
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis e.toOrthonormalBasis.toBasis
  have := ho.linearIndependent.finite
  exact _root_.not_finite Index

end Tangential.Floquet
