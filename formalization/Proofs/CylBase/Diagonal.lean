module
public import Proofs.CylBase.Continuation

/-! The variable confining potential defines an isomorphism in graph coordinates. -/
@[expose] public noncomputable section
namespace Tangential.CylBase
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

lemma control (b : Frame c T) (ha : 0 < a) (hm : lower c a m) (x : H T) :
    ‖weight b x‖ ≤ a⁻¹ * ‖diagonal b m x‖ := by
  have he : a * ‖weight b x‖^2 ≤ ⟪weight b x,diagonal b m x⟫ :=
    b.input_dense.induction_on
      (p:=fun x => a * ‖weight b x‖^2 ≤ ⟪weight b x,diagonal b m x⟫) x
      (isClosed_le (by fun_prop) (by fun_prop)) (fun u => weighted_input b u hm)
  rcases (norm_nonneg (weight b x)).eq_or_lt with h|h
  · rw [← h]; positivity
  rw [le_inv_mul_iff₀ ha]
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc,← sq]
  exact he.trans ((le_abs_self _).trans ((abs_real_inner_le_norm ..).trans_eq (mul_comm _ _)))

lemma bound (b : Frame c T) (ha : 0 < a) (hm : lower c a m) (hC : ‖m‖ ≤ C) (x : H T) :
    ‖x‖ ≤ (1+C*a⁻¹) * ‖diagonal b m x‖ := by
  have he := (Wall.mult_norm m (weight b x)).trans
    (mul_le_mul hC (control b ha hm x) (norm_nonneg _) ((norm_nonneg _).trans hC))
  have hh := norm_sub_le (diagonal b m x) (Wall.mult m (weight b x))
  rw [show diagonal b m x - Wall.mult m (weight b x) = x by
    rw [diagonal_apply,add_sub_cancel_right]] at hh
  linarith only [he,hh]

theorem invertible (b : Frame c T) (ha : 0 < a) (hm : lower c a m) :
    IsUnit (diagonal b m) := by
  obtain ⟨d,hd,hz⟩ := initial b.lines
  let α := min a d
  have hp : 0 < α := lt_min ha hd
  apply method ((Wall.mult m).comp (weight b)) (C:=1+‖m‖*α⁻¹) (by positivity)
  intro t ht x
  have hl := (hm.mono b.lines (min_le_left a d)).segment
    (hz.mono b.lines (min_le_right a d)) ht
  have hn : ‖t • m‖ ≤ ‖m‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have he := bound b hp hl hn x
  simpa only [diagonal_apply,map_smul,add_apply,
    one_apply_eq_self,smul_apply,ContinuousLinearMap.comp_apply] using he

end Tangential.CylBase
