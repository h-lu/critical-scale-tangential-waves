module
public import Proofs.RayMin.Threshold
public import Mathlib.Algebra.QuadraticDiscriminant

/-! Saturation on either side of the last variational level yields a genuine eigenvector. -/
@[expose] public noncomputable section
namespace Tangential.RayMin
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {J : E →L[ℝ] F} {x : E} {a : ℝ} {n d : ℕ}


lemma saturation (hs : ∀ x y, B x y = B y x) {D : Submodule ℝ E}
    (hl : ∀ y ∈ D, a * ‖J y‖^2 ≤ B y y) (hx : x ∈ D) (he : B x x ≤ a * ‖J x‖^2)
    (y : E) (hy : y ∈ D) : B x y = a * ⟪J x,J y⟫ := by
  have hp (t : ℝ) : 0 ≤
      (B y y - a * ‖J y‖^2) * (t*t) + 2 * (B x y - a * ⟪J x,J y⟫) * t + 0 := by
    have ht := hl _ (D.add_mem hx (D.smul_mem t hy))
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs y x,
      ← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm (J x) (J y)] at ht
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ht
    linarith only [he,ht]
  have h := discrim_le_zero hp
  rw [discrim,mul_zero,sub_zero] at h
  linarith only [sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))]

variable {X : Fin (n+1) → E} {l : Fin (n+1) → ℝ} (p : Row B J X l)
include p

lemma Row.tail : Frame B J (fun i : Fin n => X i.succ) (fun i => l i.succ) := by
  refine ⟨fun i j => ?_,fun i => p.eigen i.succ,fun y hy i =>
    (mul_le_mul_of_nonneg_right (p.top _) (sq_nonneg _)).trans (p.lower y hy)⟩
  simpa using p.pair i.succ j.succ

lemma Row.at_lower (hs : ∀ x y, B x y = B y x)
    (hx : x ∈ rest J (fun i : Fin n => X i.succ)) (he : B x x ≤ l 0 * ‖J x‖^2) :
    Eigen B J x (l 0) := p.tail.extend hs hx (saturation hs p.lower hx he)

lemma Row.at_upper {z : Fin (n+1) → ℝ}
    (he : l 0 * ‖J (part X z)‖^2 ≤ B (part X z) (part X z)) :
    Eigen B J (part X z) (l 0) := by
  have hh := he.antisymm (p.upper z)
  rw [p.mass,p.energy,Finset.mul_sum] at hh
  have h0 := (Finset.sum_eq_sum_iff_of_le
    (fun (i : Fin (n+1)) (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (p.top i) (sq_nonneg (z i)))).mp hh.symm
  intro y
  simp only [part,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    sum_inner,real_inner_smul_left,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hz : z i = 0
  · rw [hz,zero_mul,zero_mul,mul_zero]
  have hl := mul_right_cancel₀ (sq_pos_of_ne_zero hz).ne' (h0 i hi)
  rw [p.eigen i,hl,mul_left_comm]

end Tangential.RayMin
