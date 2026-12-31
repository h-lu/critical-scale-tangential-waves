module
public import Proofs.GrowthGap.Coercive

/-! Parseval lower bound allowing the low eigenspace projection to be subtracted as an L² vector. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap
open LineForm
open scoped RealInnerProductSpace

variable {A : LineForm.Weight}
theorem compare {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    {u : ι → graph A} (hj : ∀ i, J A (u i) = b i) (he : ∀ i, Eigen (u i) (κ i))
    {a : ℝ} (ha : 0 ≤ a) (v : graph A) (z : H)
    (hk : ∀ i, a ≤ κ i ∨ ⟪b i,J A v⟫ = ⟪b i,z⟫) :
    a * (‖J A v‖^2 - ‖z‖^2) ≤ ‖v‖^2 := by
  classical
  simp only [← real_inner_self_eq_norm_sq]
  have hl := (b.hasSum_inner_mul_inner (J A v) (J A v)).sub (b.hasSum_inner_mul_inner z z)
  apply le_of_tendsto (hl.mul_left a)
  apply Eventually.of_forall
  intro s
  let c := fun i => ⟪b i,J A v⟫
  have sm (i : ι) (x : graph A) : ⟪c i • u i,x⟫ = c i * ⟪u i,x⟫ :=
    real_inner_smul_left (u i) x (c i)
  let w := ∑ i ∈ s, c i • u i
  have hw : ∀ i ∈ s, ⟪b i,J A w⟫ = c i := by
    intro i hi
    simp only [w,map_sum,map_smul,hj,inner_sum,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    simp [hi]
  have heq : ⟪w,v-w⟫ = 0 := by
    unfold w at *
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [sm i,he i,hj,map_sub,inner_sub_right,hw _ hi]
    simp [c]
  have hn : 0 ≤ ⟪v-w,v-w⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hle : ⟪w,v⟫ ≤ ⟪v,v⟫ := by
    rw [inner_sub_left,heq,inner_sub_right,real_inner_comm w v] at hn
    linarith
  refine le_trans ?_ hle
  unfold w
  rw [sum_inner]
  apply Finset.sum_le_sum
  intro i _
  rw [sm i,he i,hj,real_inner_comm (b i) (J A v)]
  unfold c
  simp only [real_inner_comm (b i) z]
  rcases hk i with hh|hz
  · nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ⟪b i,J A v⟫),
      mul_nonneg ha (sq_nonneg ⟪b i,z⟫)]
  have hp := he i (u i)
  rw [hj,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,
    mul_one] at hp
  have hi : 0 ≤ κ i := hp ▸ sq_nonneg _
  rw [hz]
  nlinarith only [mul_nonneg hi (sq_nonneg ⟪b i,z⟫)]

end Tangential.GrowthGap

