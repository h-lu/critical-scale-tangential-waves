module
public import Proofs.PhaseGraph.Kernel

/-! A single mass coordinate removes the translation kernel away from zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T L r : ℝ}
  {x y z : H T} {u v : Field}

variable (b : Frame c T) (d : Frame c L)

lemma perturb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : E →L[ℝ] E} (ha : IsUnit A) (hc : IsCompactOperator (fun x => A x-B x))
    (hi : ∀ x, B x = 0 → x = 0) : IsUnit B := by
  let a := (↑ha.unit⁻¹ : E →L[ℝ] E)
  have h₁ : a*A = 1 := ha.unit.inv_mul
  have h₂ : A*a = 1 := ha.unit.mul_inv
  have hu : IsUnit (a*B) := by
    refine unit_of_compact_difference _ ?_ (fun x hx => hi x ?_)
    · have he : (fun x => x-(a*B) x) = a ∘ (fun x => A x - B x) := by
        funext x
        rw [Function.comp_apply,map_sub,← mul_apply_eq_comp,h₁]
        rfl
      rw [he]
      exact hc.clm_comp a
    have he := congrArg A hx
    rw [map_zero,← mul_apply_eq_comp,← mul_assoc,h₂,one_mul] at he
    exact he
  simpa only [← mul_assoc,h₂,one_mul] using ha.mul hu

def pin (r : ℝ) (x m : H T) : H T →L[ℝ] H T :=
  op b r x + ((innerSL ℝ m).comp b.R).smulRight m

lemma pin_apply (r : ℝ) (x m y : H T) :
    pin b r x m y = op b r x y + ⟪m,b.R y⟫ • m := rfl

lemma pin_compact (r : ℝ) (x m : H T) :
    IsCompactOperator (fun y => b.principal r y - pin b r x m y) := by
  let ℓ := (innerSL ℝ m).comp b.R
  let v := (ContinuousLinearMap.id ℝ ℝ).smulRight m
  have he : (fun y => b.principal r y - pin b r x m y) =
      ((2:ℝ) • (b.prod x : H T → H T)) - (v ∘ ℓ) := by
    funext y
    rw [pin_apply,op_apply]
    change _ = (2:ℝ) • b.prod x y - ⟪m,b.R y⟫ • m
    abel
  rw [he]
  exact ((b.prod_compact x).smul (2:ℝ)).sub ((compact_from_finite v).comp_clm ℓ)

lemma pin_unit {m : H T} (hp : IsUnit (b.principal r))
    (hk : ∀ y, op b r x y = 0 ↔ ∃ a : ℝ, y = a • z)
    (hm : ⟪m,b.R z⟫ ≠ 0) : IsUnit (pin b r x m) := by
  refine perturb hp (pin_compact b r x m) (fun y hy => ?_)
  have hz := (hk z).mpr ⟨1,(one_smul ℝ z).symm⟩
  have he := congrArg (fun v => ⟪v,b.R z⟫) hy
  simp only [pin_apply,inner_add_left,green b r x y z,hz,inner_zero_right,zero_add,
    real_inner_smul_left,inner_zero_left] at he
  have h₀ := (mul_eq_zero.mp he).resolve_right hm
  rw [pin_apply,h₀,zero_smul,add_zero] at hy
  obtain ⟨a,rfl⟩ := (hk y).mp hy
  rw [map_smul,real_inner_smul_right] at h₀
  rw [(mul_eq_zero.mp h₀).resolve_right hm,zero_smul]

end Tangential.PhaseGraph
