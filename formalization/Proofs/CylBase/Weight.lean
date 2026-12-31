module
public import Proofs.Graph.Jacobi
public import Proofs.Wall.Multiply

/-! A weighted graph estimate with constants independent of the length of the cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CylBase
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

def lower (c : Cells) (a : ℝ) (m : SupField) :=
  ∀ p : Pt, 1 + a * c.upper p.1 ≤ 2 * c.upper p.1 + m p * c.upper p.1

lemma half (hc : c.Lines) (s : ℝ) : 1 ≤ 2 * c.upper s :=
  hc.v₀_gt.le.trans (mul_le_mul_of_nonneg_left (hc.isUpper.minimum _) zero_le_two)

lemma initial (hc : c.Lines) : ∃ a : ℝ, 0 < a ∧ lower c a 0 := by
  have hp := hc.isUpper.pos 0
  have he : 1 < 2 * c.upper 0 := hc.v₀_gt
  refine ⟨2 - (c.upper 0)⁻¹,by rw [sub_pos,inv_lt_iff_one_lt_mul₀ hp]; linarith,fun p => ?_⟩
  have hs := mul_le_mul_of_nonneg_left (hc.isUpper.minimum p.1) (inv_nonneg.mpr hp.le)
  rw [inv_mul_cancel₀ hp.ne'] at hs
  simp only [show (0:SupField) p = 0 from rfl,zero_mul,add_zero]
  linarith

lemma lower.mono (h : lower c a m) (hc : c.Lines) (hs : s ≤ a) : lower c s m :=
  fun p => (add_le_add_right (mul_le_mul_of_nonneg_right hs (hc.isUpper.pos _).le) 1).trans (h p)

lemma lower.segment (h : lower c a m) (hz : lower c a 0) (hr : r ∈ Icc (0:ℝ) 1) :
    lower c a (r • m) := by
  intro p
  have he := hz p
  simp only [show (0:SupField) p = 0 from rfl,zero_mul,add_zero] at he
  simp only [smul_apply,smul_eq_mul]
  have := hr.1
  have : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  linear_combination r * h p + (1-r) * he

lemma quadratic (h : 1 ≤ 2*k) (hs : |s| ≤ 1) (h0 : 1 + a*k ≤ 2*k + r*k)
    (z X Y : ℝ) :
    a * (k*z*(k*z)) ≤
      ((s*z+k*X)*X + (0*z+k*Y)*Y + 2*k*(k*z)*z) + (k*z)*(r*(k*z)) := by
  have hk : 0 ≤ k := by linarith
  have hl : -z*X ≤ s*z*X ∨ z*X ≤ s*z*X := by
    rcases le_total 0 (z*X) with he|he
    · left
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hs).1 he]
    right
    linarith only [mul_le_mul_of_nonpos_right (abs_le.mp hs).2 he]
  have hc := mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg z)
    (add_nonneg (sq_nonneg X) (sq_nonneg Y)))
  have hm := mul_le_mul_of_nonneg_right h0 (mul_nonneg hk (sq_nonneg z))
  rcases hl with hl | hl
  · linarith only [hl,hc,hm,sq_nonneg (z-X),sq_nonneg Y]
  · linarith only [hl,hc,hm,sq_nonneg (z+X),sq_nonneg Y]

end Tangential.CylBase
