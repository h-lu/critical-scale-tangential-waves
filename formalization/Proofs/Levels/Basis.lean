module
public import Proofs.Levels.Form

@[expose] public noncomputable section
namespace Tangential.Wall.System
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u : Field} (b : System g h u)

def Eigen (v : graph g.Ω) (a : ℝ) :=
  ∀ y : graph g.Ω, b.B v y = (a+b.offset)*⟪J g.Ω v,J g.Ω y⟫

structure Resolution where
  basis : HilbertBasis ℕ ℝ (H g.Ω)
  l : ℕ → ℝ
  vec : ℕ → graph g.Ω
  mono : Monotone l
  top : Tendsto l atTop atTop
  mass : ∀ i, J g.Ω (vec i) = basis i
  eigen : ∀ i, b.Eigen (vec i) (l i)

lemma reorder {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : HilbertBasis ι ℝ E) (p : ℕ ≃ ι) :
    ∃ B : HilbertBasis ℕ ℝ E, ∀ i, B i = e (p i) := by
  have ho := e.orthonormal.comp p p.injective
  have hz : ⊤ ≤ (Submodule.span ℝ (range (e ∘ p))).topologicalClosure := by
    rw [p.surjective.range_comp,e.dense_span]
  exact ⟨HilbertBasis.mk ho hz,by rw [HilbertBasis.coe_mk]; exact fun _ => rfl⟩

lemma resolution : Nonempty b.Resolution := by
  have hc := b.dom.compact_mass
  obtain ⟨s,e,κ,x,he,hp,_,hj,hk,_⟩ :=
    b.coercive.exists_hilbertBasis_forall_apply_eq_smul_inner hc (dense b.dom.opened) b.symm
  have hi : ∀ i, J g.Ω (x i) = e i := by rw [he];exact hj
  have hf := b.coercive.finite_setOf_le_of_orthonormal hc e.orthonormal hp hi hk
  let := b.dom.infinite_index b.nonempty e
  obtain ⟨p,hm,ht⟩ := Floquet.enumeration κ hf
  obtain ⟨B,hB⟩ := reorder e p
  refine ⟨B,fun i => κ (p i) - b.offset,x ∘ p,
    fun _ _ h => sub_le_sub (hm h) le_rfl,
    tendsto_atTop.2 (fun t => (ht.eventually (eventually_ge_atTop (t+b.offset))).mono
      fun _ hh => le_sub_iff_add_le.mpr hh),fun i => (hi _).trans (hB i).symm,fun i y => ?_⟩
  rw [sub_add_cancel]
  exact hk _ _

end Tangential.Wall.System
