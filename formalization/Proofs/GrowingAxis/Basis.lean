module
public import Proofs.GrowingAxis.Stretch

/-! The compact graph argument of Spectrum.Basis and Spectrum.Rayleigh with an excluded eigendirection. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation LineForm
open scoped RealInnerProductSpace

variable {A : LineForm.Weight}

lemma basis (hc : IsCompactOperator (J A)) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (κ : s → ℝ) (u : s → graph A),
      (∀ i, J A (u i) = b i) ∧ (∀ i, Eigen (u i) (κ i)) ∧
      (∀ C, {i | κ i ≤ C}.Finite) := by
  let B : graph A →L[ℝ] graph A →L[ℝ] ℝ := innerSL ℝ (E := graph A)
  have hb : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1*‖u‖*‖u‖ ≤ ⟪u,u⟫
    rw [one_mul,real_inner_self_eq_norm_sq,sq]
  have hsy : ∀ u v : graph A, B u v = B v u := fun u v => real_inner_comm v u
  obtain ⟨s,b,κ,u,hb',hp,_,hj,he,_⟩ :=
    hb.exists_hilbertBasis_forall_apply_eq_smul_inner hc (dense A) hsy
  have hu : ∀ i, J A (u i) = b i := by rw [hb']; exact hj
  exact ⟨s,b,κ,u,hu,he,hb.finite_setOf_le_of_orthonormal hc b.orthonormal hp hu he⟩

theorem rayleigh {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    {u : ι → graph A} (hj : ∀ i, J A (u i) = b i) (he : ∀ i, Eigen (u i) (κ i))
    {a : ℝ} (v : graph A) (ha : ∀ i, a ≤ κ i ∨ ⟪b i,J A v⟫ = 0) :
    a * ‖J A v‖^2 ≤ ‖v‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  apply le_of_tendsto (((b.hasSum_inner_mul_inner (J A v) (J A v)).mul_left a))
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
  rcases ha i with hk|hz
  · nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ⟪b i,J A v⟫)]
  simp [hz]


end Tangential.GrowingAxis

