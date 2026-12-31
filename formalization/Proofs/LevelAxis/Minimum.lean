module
public import Proofs.LevelAxis.Kernel

/-! A strict Rayleigh test forces an eigenvalue below the same threshold on a closed form subspace. -/
@[expose] public noncomputable section
namespace Tangential.LevelAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open scoped RealInnerProductSpace

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {L : E →L[ℝ] F} {x : E} {d : ℝ}

omit [CompleteSpace E] in
lemma positive (hb : IsCoercive B) {z : E} (hz : z ≠ 0) : 0 < B z z := by
  obtain ⟨c,hc,ht⟩ := hb
  exact (mul_pos (mul_pos hc (norm_pos_iff.mpr hz)) (norm_pos_iff.mpr hz)).trans_le (ht z)

lemma estimate (hb : IsCoercive B) (hs : ∀ x y, B x y = B y x) (hl : L ≠ 0) (x : E) :
    ‖hb.formSolutionOperator L‖⁻¹ * ‖L x‖^2 ≤ B x x := by
  let T := hb.formSolutionOperator L
  let y := hb.formSolutionMap L (L x)
  have hp : 0 < ‖T‖ := norm_pos_iff.mpr (hb.formSolutionOperator_ne_zero hl)
  have hx : B y x = ‖L x‖^2 :=
    (hb.apply_formSolutionMap L (L x) x).trans (real_inner_self_eq_norm_sq _)
  have hy : B y y ≤ ‖T‖*‖L x‖^2 := by
    rw [hb.apply_formSolutionMap]
    rw [show L y = T (L x) from (hb.formSolutionOperator_apply L (L x)).symm]
    refine ((le_abs_self _).trans (abs_real_inner_le_norm ..)).trans ?_
    rw [pow_two,← mul_assoc,mul_comm (‖T‖ * ‖L x‖)]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
  have hh : 0 ≤ B (‖T‖ • x - y) (‖T‖ • x - y) := by
    obtain ⟨c,hc,ht⟩ := hb
    exact le_trans (by positivity) (ht _)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hs x y,hx] at hh
  rw [inv_mul_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,hy]

lemma attain (hb : IsCoercive B) (hs : ∀ x y, B x y = B y x)
    (hc : IsCompactOperator L) (ht : B x x < d * ‖L x‖^2) :
    ∃ κ : ℝ, κ < d ∧ ∃ z : E, L z ≠ 0 ∧ ∀ v : E, B z v = κ * ⟪L z,L v⟫ := by
  have hx : L x ≠ 0 := by
    intro hz
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
    obtain ⟨c,hc,ht'⟩ := hb
    exact ((ht' x).trans_lt ht).not_ge (by positivity)
  have hl : L ≠ 0 := fun e => hx (by rw [e,zero_apply])
  have hh := (estimate hb hs hl x).trans_lt ht
  obtain ⟨z,hz,he⟩ := hb.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hc hs hl
  refine ⟨_,lt_of_mul_lt_mul_right hh (sq_nonneg _),z,?_,he⟩
  intro hv
  have hy := he z
  rw [hv,inner_zero_left,mul_zero] at hy
  exact (positive hb hz).ne' hy

end Tangential.LevelAxis
