module
public import Proofs.NeumannGap.Compact

/-! The constrained Rayleigh quotient on a closed Hilbert subspace. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem attain {L : E →L[ℝ] H} (hL : IsCompactOperator L) (d : ℝ)
    (hx : ¬ ∃ κ : ℝ, d < κ ∧ ∀ u : E, κ * ‖L u‖^2 ≤ ‖u‖^2) :
    ∃ κ : ℝ, κ ≤ d ∧ ∃ u : E, L u ≠ 0 ∧ ∀ v : E, ⟪u,v⟫ = κ * ⟪L u,L v⟫ := by
  have hl : L ≠ 0 := by
    rintro rfl
    exact hx ⟨d+1,by linarith,by simp⟩
  let B := innerSL ℝ (E := E)
  have hb : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1*‖u‖*‖u‖ ≤ ⟪u,u⟫
    rw [one_mul,real_inner_self_eq_norm_sq,sq]
  have he : hb.formSolutionMap L = adjoint L := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left]
    exact hb.apply_formSolutionMap L x y
  have hn : ‖hb.formSolutionOperator L‖ = ‖L‖^2 := by
    have hh : hb.formSolutionOperator L = L.comp (hb.formSolutionMap L) :=
      ContinuousLinearMap.ext (hb.formSolutionOperator_apply L)
    rw [hh,he]
    simpa only [adjoint_adjoint,LinearIsometryEquiv.norm_map,sq] using
      norm_adjoint_comp_self (adjoint L)
  have hg : ‖hb.formSolutionOperator L‖⁻¹ ≤ d := by
    by_contra! h
    refine hx ⟨_,h,fun u => ?_⟩
    rw [hn,inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hl)),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _
  obtain ⟨u,hu,heq⟩ := hb.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hL
    (fun a b => real_inner_comm b a) hl
  refine ⟨_,hg,u,?_,heq⟩
  intro hz
  have hh : ⟪u,u⟫ = ‖hb.formSolutionOperator L‖⁻¹ * ⟪L u,L u⟫ := heq u
  rw [hz,inner_zero_left,mul_zero,inner_self_eq_zero] at hh
  exact hu hh

lemma multiplier {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V →ₗ[ℝ] ℝ)
    (h : ∀ v : V, b v = 0 → a v = 0) : ∃ t : ℝ, ∀ v, a v = t * b v := by
  by_cases hb : ∀ w, b w = 0
  · exact ⟨0,fun v => by rw [h _ (hb _),zero_mul]⟩
  push Not at hb
  obtain ⟨w,hw⟩ := hb
  refine ⟨a w / b w,fun v => ?_⟩
  have hg := h (b w • v - b v • w) (by simp [mul_comm])
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hg
  rw [div_mul_eq_mul_div,eq_div_iff hw,mul_comm]
  exact hg.trans (mul_comm _ _)

end Tangential.NeumannGap

