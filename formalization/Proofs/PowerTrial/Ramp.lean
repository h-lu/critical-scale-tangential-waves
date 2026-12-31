module
public import Proofs.PowerForm.Stationary

/-! Independent transition widths at the two ends of a scalar trial interval. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Ends Deformation MovingTest GrowingFlux PowerForm

variable {q p : Line} {l r e w z x y K B ε : ℝ} {I : Set ℝ}

def cap (l r e w : ℝ) : Line := fun z => ramp e (z-l) + ramp w (r-z) - 1

structure Width (l r e w : ℝ) : Prop where
  left : 0 < e
  right : 0 < w
  room : l+e ≤ r-w

lemma cap_der (l r e w z : ℝ) :
    deriv (cap l r e w) z = deriv (ramp e) (z-l) - deriv (ramp w) (r-z) := by
  have hl := (((ramp_reg e).differentiable (by simp) (z-l)).hasDerivAt.comp z
    ((hasDerivAt_id' _).sub_const l))
  have hr := (((ramp_reg w).differentiable (by simp) (r-z)).hasDerivAt.comp z
    ((hasDerivAt_id' _).const_sub r))
  have hh := ((hl.add hr).sub_const 1).deriv
  rw [mul_one,mul_neg_one,← sub_eq_add_neg] at hh
  exact hh

lemma cap_one (h : Width l r e w) (hz : z ∈ Icc (l+e) (r-w)) : cap l r e w z = 1 := by
  rw [cap,ramp_right h.left (by linarith only [hz.1,h.left]),
    ramp_right h.right (by linarith only [hz.2,h.right])]
  ring

lemma cap_support (h : Width l r e w) : tsupport (cap l r e w) ⊆ Ioo l r := by
  have hh : Function.support (cap l r e w) ⊆ Icc (l+e/4) (r-w/4) := by
    intro z hz
    by_contra he
    apply hz
    rcases not_and_or.mp he with ht|ht
    · rw [cap,ramp_left h.left (by linarith only [ht]),
        ramp_right h.right (by linarith only [ht,h.left,h.right,h.room])]
      ring
    rw [cap,ramp_left h.right (by linarith only [ht]),
      ramp_right h.left (by linarith only [ht,h.left,h.right,h.room])]
    ring
  exact (closure_minimal hh isClosed_Icc).trans (fun _ hz =>
    ⟨by linarith only [hz.1,h.left],by linarith only [hz.2,h.right]⟩)

lemma cap_compact (h : Width l r e w) : compactLine (cap l r e w) :=
  ⟨(((ramp_reg e).comp (contDiff_id.sub contDiff_const)).add
    ((ramp_reg w).comp (contDiff_const.sub contDiff_id))).sub contDiff_const,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans ((cap_support h).trans Ioo_subset_Icc_self))⟩

end Tangential.PowerTrial
