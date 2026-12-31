module
public import Proofs.Layer.Power

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {C a : ℝ} {A : ℝ → Field}

/-- The full tangential class, uniformly over a family known only
to have the zeroth-order error from the unsmoothed maximum. -/
theorem of_size (hg : g.Admissible) (hC : 0 < C) (M : ℕ) (hM : 2 ≤ M) :
    Estimate fun B h => ∀ u, g.Solution h u → g.Size (u-g.m) (C*h) → g.Layer h u B M 1 := by
  obtain ⟨b⟩ := patch_exists hg
  choose D hd he using b.each hC
  obtain ⟨B,hB⟩ := ((finite_Iic M).image D).bddAbove
  have hb (j : ℕ) (hj : j ≤ M) : D j ≤ B := hB (mem_image_of_mem _ hj)
  have hp := (hd M).trans_le (hb _ le_rfl)
  have hv := (eventually_all_finite (finite_Iic M)).mpr (fun j _ => he j)
  refine ⟨B,hp,small_iff.mpr ?_⟩
  filter_upwards [hv,small_iff.mp (Decay.exterior_bound hg hC)] with h hh hs u hu hz
  refine ⟨hp,hM,⟨zero_le_one,le_rfl⟩,fun j hj y r hr => ?_,hs _ hz⟩
  rw [one_mul]
  exact (hh j hj u hu hz y r hr).trans
    (mul_le_mul_of_nonneg_right (hb _ hj) (Real.rpow_nonneg hu.1.le _))

theorem upper (hg : g.Admissible) (hC : 0 < C) (hs : Small fun h => Selected g A h a C)
    (M : ℕ) (hM : 2 ≤ M) : Estimate fun B h => g.Layer h (A h) B M 1 := by
  obtain ⟨B,hB,hb⟩ := of_size hg hC M hM
  refine ⟨B,hB,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp hs,small_iff.mp hb] with h hh ht using ht _ hh.sol hh.size

theorem bounded (hg : g.Admissible) (hC : 0 < C) (hs : Small fun h => Selected g A h a C)
    {B : ℝ} (hB : 0 < B) (M : ℕ) (hM : 2 ≤ M) :
    Estimate fun L h => ∀ u, g.BoundedLayer A B h u → g.Layer h u L M 1 := by
  obtain ⟨L,hL,hl⟩ := of_size hg (add_pos hC hB) M hM
  refine ⟨L,hL,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp hs,small_iff.mp hl] with h hh ht u hu
  exact ht u hu.1 (Decay.difference hh hu)

end Tangential.Wall.Layer
