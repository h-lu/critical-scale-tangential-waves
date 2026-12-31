module
public import Proofs.LevelAxis.Minimum

/-! Attainment and the exact lower bound on a closed subspace of the energy space. -/
@[expose] public noncomputable section
namespace Tangential.RayMin
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {J : E →L[ℝ] F} {x : E} {a : ℝ} {n d : ℕ}


def Eigen (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] F) (x : E) (a : ℝ) :=
  ∀ y, B x y = a * ⟪J x,J y⟫

structure CompactForm (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] F) : Prop where
  coercive : IsCoercive B
  symm : ∀ x y, B x y = B y x
  compact : IsCompactOperator J

lemma CompactForm.first (b : CompactForm B J) (D : Submodule ℝ E) [CompleteSpace D]
    (hx : x ∈ D) (hn : J x ≠ 0) :
    ∃ a : ℝ, ∃ v ∈ D, ⟪J v,J v⟫ = 1 ∧ (∀ y ∈ D, B v y = a * ⟪J v,J y⟫) ∧
      ∀ y ∈ D, a * ‖J y‖^2 ≤ B y y := by
  let A : D →L[ℝ] D →L[ℝ] ℝ := ((B.comp D.subtypeL).flip.comp D.subtypeL).flip
  let L := J.comp D.subtypeL
  have ht : L ≠ 0 := fun h => hn (congrArg (fun j : D →L[ℝ] F => j ⟨x,hx⟩) h)
  have ha : IsCoercive A := by
    obtain ⟨k,hk,h⟩ := b.coercive
    exact ⟨k,hk,fun v => h v.val⟩
  have hs : ∀ v w, A v w = A w v := fun v w => b.symm v.val w.val
  obtain ⟨u,hu,he⟩ := ha.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner
    (b.compact.comp_clm D.subtypeL) hs ht
  have hp : L u ≠ 0 := by
    intro hz
    have hh := he u
    rw [hz,inner_zero_left,mul_zero] at hh
    exact (LevelAxis.positive ha hu).ne' hh
  let z := ‖L u‖⁻¹ • u
  refine ⟨‖ha.formSolutionOperator L‖⁻¹,z.val,z.property,?_,fun y hy => ?_,
    fun y hy => LevelAxis.estimate ha hs ht ⟨y,hy⟩⟩
  · change ⟪L z,L z⟫ = 1
    rw [real_inner_self_eq_norm_sq,show L z = ‖L u‖⁻¹ • L u from map_smul L _ _,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp),one_pow]
  change A z ⟨y,hy⟩ = ‖ha.formSolutionOperator L‖⁻¹ * ⟪L z,L ⟨y,hy⟩⟫
  rw [show z = _ from rfl,map_smul,smul_apply,smul_eq_mul,he,map_smul,real_inner_smul_left,
    mul_left_comm]

end Tangential.RayMin
