module
public import Proofs.ModeTurns.Common

/-! Uniform avoidance of the origin follows from convergence at moving points of a period. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


lemma avoids_self {p : Pt} (h : p ≠ 0) : Avoids p p := by
  intro t _ he
  rw [← add_smul,sub_add_cancel,one_smul] at he
  exact h he

lemma stable {T : ℝ} {X : ℕ → ℝ → Pt} {Y : ℝ → Pt}
    (hT : 0 < T) (hx : ∀ i, Loop T (X i)) (hy : Loop T Y)
    (h : ∀ y, ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc 0 T) → Tendsto t atTop (𝓝 y) →
      Tendsto (fun i => X i (t i)) atTop (𝓝 (Y y))) :
    ∀ᶠ i in atTop, turns T (X i) = turns T Y := by
  have he : ∀ᶠ i in atTop, ∀ t : Icc 0 T, t ∈ univ → Avoids (X i t) (Y t) := by
    refine PowerFull.uniform (Q:=fun i (t : Icc 0 T) => Avoids (X i t) (Y t))
      isCompact_univ ?_
    intro y t ht
    have hv := (continuous_subtype_val.tendsto y).comp ht
    exact ModeGaussian.persist (h y (fun i => t i) (fun i => (t i).property) hv)
      ((hy.cont.tendsto _).comp hv) (avoids_self (hy.nz y))
  filter_upwards [he] with i hi
  apply (hx i).equal hy
  intro t
  obtain ⟨l,hl,_⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  rw [zero_add] at hl
  have ha : Avoids (X i (t + l • T)) (Y (t + l • T)) :=
    hi ⟨_,Ico_subset_Icc_self hl⟩ (mem_univ _)
  rwa [(hx i).per.zsmul l,hy.per.zsmul l] at ha

end Tangential.ModeTurns
