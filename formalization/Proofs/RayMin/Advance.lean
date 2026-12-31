module
public import Proofs.RayMin.Frame

/-! Each constrained minimum is an unconstrained eigenvector. -/
@[expose] public noncomputable section
namespace Tangential.RayMin
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {J : E →L[ℝ] F} {x : E} {a : ℝ} {n d : ℕ}

variable {X : Fin n → E} {l : Fin n → ℝ}


variable (p : Frame B J X l)
include p

lemma Frame.extend (hs : ∀ x y, B x y = B y x) (hx : x ∈ rest J X)
    (he : ∀ y ∈ rest J X, B x y = a*⟪J x,J y⟫) : Eigen B J x a := by
  have ht (z : Fin n → ℝ) : B x (part X z) = 0 ∧ ⟪J x,J (part X z)⟫ = 0 := by
    rw [hs,real_inner_comm]
    simp only [part,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,sum_inner,
      real_inner_smul_left]
    exact ⟨Finset.sum_eq_zero fun i _ => by rw [p.eigen i,mem.mp hx i,mul_zero,mul_zero],
      Finset.sum_eq_zero fun i _ => by rw [mem.mp hx i,mul_zero]⟩
  intro y
  have h := he _ (p.remove y)
  rwa [map_sub,(ht _).1,sub_zero,map_sub,inner_sub_right,(ht _).2,sub_zero] at h

lemma Frame.add (hx : x ∈ rest J X) (hn : ⟪J x,J x⟫ = 1) (he : Eigen B J x a)
    (hl : ∀ y ∈ rest J X, a * ‖J y‖^2 ≤ B y y) :
    Frame B J (Fin.cons x X) (Fin.cons a l) := by
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa using hn
    · simp
      rw [real_inner_comm]
      exact mem.mp hx _
    · simp [mem.mp hx]
    simp [p.pair]
  · intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact p.eigen i
  intro y hy i
  have h : y ∈ rest J X := mem.mpr fun j => mem.mp hy j.succ
  cases i using Fin.cases with
  | zero => exact hl y h
  | succ i => exact p.bound y h i

lemma Frame.le (hx : x ∈ rest J X) (hn : ⟪J x,J x⟫ = 1) (he : Eigen B J x a)
    (i : Fin n) : l i ≤ a := by
  have h := p.bound x hx i
  rwa [he x,← real_inner_self_eq_norm_sq,hn,mul_one,mul_one] at h

end Tangential.RayMin
