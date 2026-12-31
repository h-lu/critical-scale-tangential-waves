module
public import Proofs.Rectangle.Schur

/-! Finite matrices are indexed by natural numbers, with every sum
explicitly restricted to the specified set. No choice of an ordering
is part of the quadratic-form argument. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Finset Set
abbrev Vec := ℕ → ℝ
abbrev Mat := ℕ → ℕ → ℝ

def lin (s : Finset ℕ) (a u : Vec) := ∑ i ∈ s, u i * a i
def quad (s : Finset ℕ) (A : Mat) (u : Vec) := ∑ i ∈ s, ∑ j ∈ s, u i*u j*A i j
def diag (a : Vec) : Mat := fun i j => if i=j then a i else 0
def outer (a : Vec) : Mat := fun i j => a i*a j
def gram (s : Finset ℕ) (w : Vec) (A : Mat) : Mat :=
  fun i j => ∑ l ∈ s, w l*(A l i * A l j)

variable {r : ℕ → Idx} {s : Finset ℕ} {f U : Field} {k z : ℝ}

lemma quad_add (s : Finset ℕ) (A B : Mat) (u : Vec) :
    quad s (A+B) u = quad s A u + quad s B u := by
  simp only [quad,Pi.add_apply,mul_add,sum_add_distrib]

lemma quad_sub (s : Finset ℕ) (A B : Mat) (u : Vec) :
    quad s (A-B) u = quad s A u - quad s B u := by
  simp only [quad,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma quad_smul (a : ℝ) (s : Finset ℕ) (A : Mat) (u : Vec) :
    quad s (a • A) u = a * quad s A u := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,mul_sum]

lemma quad_diag (s : Finset ℕ) (a u : Vec) :
    quad s (diag a) u = ∑ i ∈ s, u i^2 * a i := by
  simp only [quad,diag,mul_ite,mul_zero,sum_ite_eq,sq]
  exact sum_congr rfl fun _ hi => ite_eq_left hi

lemma quad_outer (s : Finset ℕ) (a u : Vec) :
    quad s (outer a) u = lin s a u ^ 2 := by
  rw [quad,lin,sq,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm ..

lemma quad_gram (s : Finset ℕ) (w : Vec) (A : Mat) (u : Vec) :
    quad s (gram s w A) u = ∑ l ∈ s, w l * lin s (A l) u ^ 2 := by
  simp only [quad,gram,mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← quad_outer,quad]
  simp only [outer,mul_left_comm _ (w l),mul_sum]

def B (U : Field) (r : ℕ → Idx) : Mat := fun i j => M (U*e (r i)) (e (r j))
def weights (r : ℕ → Idx) : Vec := fun i => wt (r i)

lemma B_lin (hu : Continuous U) (u : Vec) (i : ℕ) :
    M (e (r i)) (U*comb s r u) = lin s (B U r i) u := by
  rw [M_sym,M_mul,M_comb _ _ _ (hu.mul (cont _))]
  exact sum_congr rfl fun j _ => by rw [M_sym]; rfl

lemma B_quad (hu : Continuous U) (s : Finset ℕ) (r : ℕ → Idx) (u : Vec) :
    M (U*comb s r u) (comb s r u) = quad s (B U r) u := by
  rw [M_sym,M_comb _ _ _ (hu.mul (comb_smooth ..).continuous)]
  refine sum_congr rfl fun i _ => ?_
  rw [B_lin hu,lin,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

lemma proj_quad (hu : Continuous U) (hr : InjOn r s) (u : Vec) :
    M (proj s r (U*comb s r u)) (proj s r (U*comb s r u)) =
      quad s (gram s (weights r) (B U r)) u := by
  rw [proj,M_comb_sq hr,quad_gram]
  refine sum_congr rfl fun i _ => ?_
  rw [coef,B_lin hu,weights]
  have hh := wt_pos (r i)
  field_simp

end Tangential.Rect
