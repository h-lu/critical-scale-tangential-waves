module
public import Proofs.Rectangle.Quad

/-! A finite sufficient condition for a lower bound away from one
explicit functional. Its coefficients may all be zero. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Finset Set

def kinetic (k z : ℝ) (r : ℕ → Idx) : Vec :=
  fun i => (wt (r i):ℝ)⁻¹ * (val k (r i) - z)
def matrix (s : Finset ℕ) (r : ℕ → Idx) (k z : ℝ) (U : Field) : Mat :=
  diag (kinetic k z r) + B U r -
    (1/9:ℝ) • (B (U*U) r - gram s (weights r) (B U r))

variable {U f : Field} {s : Finset ℕ} {r : ℕ → Idx} {k z : ℝ}

lemma reduced_matrix (hu : Continuous U) (hr : InjOn r s) (u : Vec) (k z : ℝ) :
    reduced s r k z U (comb s r u) = quad s (matrix s r k z U) u := by
  have hp : M (U*comb s r u) (U*comb s r u) = quad s (B (U*U) r) u := by
    rw [← B_quad (hu.mul hu),M,M,mul_assoc U U,mul_comm (U*comb s r u) (U*comb s r u)]
    congr 1
    ring
  have hk : quad s (diag (kinetic k z r)) u =
      K k (comb s r u) (comb s r u) - z*M (comb s r u) (comb s r u) := by
    rw [quad_diag,K_comb_sq hr,M_comb_sq hr,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold kinetic; ring
  rw [matrix,quad_sub,quad_add,quad_smul,quad_sub,hk,reduced,Q,hp,B_quad hu,proj_quad hu hr]
  ring

structure Check (s : Finset ℕ) (r : ℕ → Idx) (k z : ℝ) (U : Field) (v : Vec) : Prop where
  inj : InjOn r s
  low : ∀ i, val k i < 81/4 → ∃ j ∈ s, r j = i
  cont : Continuous U
  lower : floor z U
  sign : ∀ u, 0 ≤ quad s (matrix s r k z U + outer v) u

def constraint (s : Finset ℕ) (r : ℕ → Idx) (v : Vec) (f : Field) := lin s v (coef r f)

namespace Check
variable {v : Vec} (h : Check s r k z U v)
include h

theorem bound (hf : ContDiff ℝ 2 f) (hz : constraint s r v f = 0) : 0 ≤ Q k z U f := by
  have hx := h.sign (coef r f)
  unfold constraint at hz
  rw [quad_add,quad_outer,hz,zero_pow (by decide),add_zero,← reduced_matrix h.cont h.inj] at hx
  exact hx.trans (schur hf h.inj h.low h.cont h.lower)

theorem compare (hf : ContDiff ℝ 2 f) (hz : constraint s r v f = 0) {V : Field}
    (hv : Continuous V) {w d : ℝ} (hk : k^2 ≤ w^2) (hm : ∀ x ∈ sqr, U x-z ≤ V x-d) :
    0 ≤ Q w d V f := by
  have hh := h.bound hf hz
  have he : K k f f ≤ K w f f := by
    rw [K,K,div_pow,div_pow]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hk (sq_nonneg _)) (M_pos _))
  have hc := hf.continuous
  have hu : Continuous (U*f*f + d • (f*f)) := ((h.cont.mul hc).mul hc).add ((hc.mul hc).const_smul d)
  have hv' : Continuous (V*f*f + z • (f*f)) := ((hv.mul hc).mul hc).add ((hc.mul hc).const_smul z)
  have hp : J (U*f*f + d • (f*f)) ≤ J (V*f*f + z • (f*f)) := by
    refine J_le hu hv' fun x hx => ?_
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right (hm x hx) (sq_nonneg (f x))]
  have hd : Continuous (d • (f*f)) := (hc.mul hc).const_smul d
  have hz' : Continuous (z • (f*f)) := (hc.mul hc).const_smul z
  rw [J_add ((h.cont.mul hc).mul hc) hd,J_add ((hv.mul hc).mul hc) hz',J_smul,J_smul] at hp
  unfold Q M at hh ⊢
  linarith only [hh,hp,he]

end Check

lemma constraint_add (s : Finset ℕ) (r : ℕ → Idx) (v : Vec)
    {g : Field} (hf : Continuous f) (hg : Continuous g) :
    constraint s r v (f+g) = constraint s r v f + constraint s r v g := by
  rw [constraint,constraint,constraint,lin,lin,lin,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [coef]
  rw [M_sym,M_add hf hg (cont _),M_sym f,M_sym g]
  ring

lemma constraint_smul (s : Finset ℕ) (r : ℕ → Idx) (v : Vec) (a : ℝ) (f : Field) :
    constraint s r v (a • f) = a*constraint s r v f := by
  rw [constraint,constraint,lin,lin,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [coef]
  rw [M_sym,M_smul,M_sym f]
  ring

end Tangential.Rect
