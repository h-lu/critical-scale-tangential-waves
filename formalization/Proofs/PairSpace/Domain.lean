module
public import Proofs.TraceTurn.Endpoint
public import Proofs.RayMin.Threshold

/-! The two projected components describe a closed subspace of the product Sobolev space. -/
@[expose] public noncomputable section
namespace Tangential.PairSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}


abbrev Pair (g : Geometry) := WithLp 2 (graph g.Ω × graph g.Ω)

def fixed (g : Geometry) : Pair g →L[ℝ] graph g.Ω :=
  (2:ℝ)⁻¹ • (WithLp.fstL 2 ℝ _ _ + WithLp.sndL 2 ℝ _ _)

def flipped (g : Geometry) : Pair g →L[ℝ] graph g.Ω :=
  (2:ℝ)⁻¹ • (WithLp.fstL 2 ℝ _ _ - WithLp.sndL 2 ℝ _ _)

def space (b : Setup g h R) : Submodule ℝ (Pair g) :=
  (LevelPure.space b).comap (fixed g).toLinearMap ⊓
  (LevelAxis.space b).comap (flipped g).toLinearMap

lemma closed (b : Setup g h R) : IsClosed (space b : Set (Pair g)) :=
  ((LevelPure.closed b).preimage (fixed g).continuous).inter
    ((LevelAxis.closed b).preimage (flipped g).continuous)

instance complete : CompleteSpace (space b) := (closed b).completeSpace_coe

lemma member (b : Setup g h R) {x : Pair g} (hx : Rep x.fst w.1) (hy : Rep x.snd w.2) :
    x ∈ space b ↔ g.reflectedD h R w := by
  have ha : Rep (fixed g x) ((2:ℝ)⁻¹ • (w.1+w.2)) := (hx.add hy).smul _
  have hd : Rep (flipped g x) (DeformGap.delta w.1 w.2) := by
    have hh := (hx.add (hy.smul (-1))).smul (2:ℝ)⁻¹
    simp only [neg_one_smul,← sub_eq_add_neg] at hh
    exact hh
  change (fixed g x ∈ LevelPure.space b ∧ flipped g x ∈ LevelAxis.space b) ↔ _
  rw [LevelPure.iff_mem b ha,← LevelAxis.iff_mem b hd]
  refine ⟨fun h => ?_,fun h => ⟨LevelSplit.pure b h,LevelSplit.anti b h⟩⟩
  have hh := b.add h.1 h.2
  have he : ((2:ℝ)⁻¹ • (w.1+w.2),(2:ℝ)⁻¹ • (w.1+w.2)) +
      (DeformGap.delta w.1 w.2,-DeformGap.delta w.1 w.2) = w := by
    ext1 <;> simp only [Prod.fst_add,Prod.snd_add,DeformGap.delta] <;> module
  exact he ▸ hh

end Tangential.PairSpace
