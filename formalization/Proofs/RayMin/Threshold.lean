module
public import Proofs.RayMin.Ordered

/-! Strict variational thresholds of the finite row. -/
@[expose] public noncomputable section
namespace Tangential.RayMin
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {J : E →L[ℝ] F} {x : E} {a : ℝ} {n d : ℕ}


variable {X : Fin (n+1) → E} {l : Fin (n+1) → ℝ} (p : Row B J X l)
include p

lemma Row.positive {z : Fin (n+1) → ℝ} (hz : z ≠ 0) : 0 < ‖J (part X z)‖^2 := by
  rw [p.mass]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma Row.upper (z : Fin (n+1) → ℝ) : B (part X z) (part X z) ≤ l 0 * ‖J (part X z)‖^2 := by
  rw [p.mass,p.energy,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p.top i) (sq_nonneg _)

lemma Row.strict :
    Directions ℝ (fun v => 0 < ‖J v‖^2 ∧ B v v < a * ‖J v‖^2) (n+1) ↔ l 0 < a := by
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨z,hz,he⟩ := cancel J (fun i : Fin n => X i.succ) (Nat.lt_succ_self n) Y
    exact lt_of_mul_lt_mul_right ((p.lower _ he).trans_lt (hY z hz).2) (sq_nonneg _)
  intro ha
  exact ⟨X,fun z hz => ⟨p.positive hz,(p.upper z).trans_lt
    (mul_lt_mul_of_pos_right ha (p.positive hz))⟩⟩

end Tangential.RayMin
