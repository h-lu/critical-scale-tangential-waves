module
public import Proofs.PhaseRadial.Balance

/-! Smooth operator families for the phase correction, in the fixed Hilbert space. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSolve
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ}
variable (b : Frame c c.LStar) (h : ActionData c F P)

def both (Z : Pt) := L b Z + b.resonance.comp b.R

def baseSolve (Z : Pt) := Ring.inverse (both b Z)
def pinSolve (Z : Pt) := Ring.inverse (pinnedOp b Z)
def response (Z : Pt) := baseSolve b Z (forcing b Z)
def gain (Z : Pt) := E b Z + delta c Z • response b Z
def factor (Z : Pt) := 2-2*deriv c.k (action Z)*(inertia c Z-Q b Z (response b Z))

lemma invert {A : H c.LStar →L[ℝ] H c.LStar} (ha : IsUnit A) (x : H c.LStar) :
    A (Ring.inverse A x) = x :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel A ha) x

lemma both_apply (Z : Pt) (y : H c.LStar) :
    both b Z y = L b Z y + b.resonance (b.R y) := rfl

lemma factor_zero : factor b 0 = 2 := by
  simp [factor,inertia,act_zero,Q,forcing_zero]

lemma gain_zero : gain b 0 = 0 := by simp only [gain,E_zero,delta_zero,zero_smul,zero_add]

include h

lemma both_zero : both b 0 = b.augmented := by rw [both,L_zero b h]; rfl

lemma forcing_smooth (hz : action Z < c.jMax) : ContDiffAt ℝ ∞ (forcing b) Z :=
  ((contDiffAt_const.mul (speed_smooth h hz)).div_const _).smul
    (b.angularOp.contDiff.contDiffAt.comp Z (disk_analytic b h hz).contDiffAt)

lemma inertia_smooth (hz : action Z < c.jMax) : ContDiffAt ℝ ∞ (inertia c) Z :=
  (act_analytic Z).contDiffAt.div (speed_smooth h hz) (PhaseRadial.k_pos h hz).ne'

lemma L_smooth (hz : action Z < c.jMax) : ContDiffAt ℝ ∞ (L b) Z := by
  have hr : ContDiffAt ℝ ∞ (ratio c) Z := (speed_smooth h hz).div_const _
  have hx : ContDiffAt ℝ ∞ (fun Z => b.prod (disk b Z)) Z :=
    b.prod.contDiff.contDiffAt.comp Z (disk_analytic b h hz).contDiffAt
  unfold L op Frame.principal
  exact (contDiffAt_const.add (((hr.pow 2).sub contDiffAt_const).smul contDiffAt_const)).sub
    ((contDiffAt_const (c:=(2:ℝ))).smul hx)

lemma both_smooth (hz : action Z < c.jMax) : ContDiffAt ℝ ∞ (both b) Z :=
  (L_smooth b h hz).add contDiffAt_const

lemma pin_smooth (hz : action Z ∈ Ioo 0 c.jMax) : ContDiffAt ℝ ∞ (pinSolve b) Z := by
  have hs := sine_smooth b hz.1
  have ht : ContDiffAt ℝ ∞ (pinnedOp b) Z :=
    (L_smooth b h hz.2).add
      ((((innerSL ℝ).contDiff.contDiffAt.comp Z hs).clm_comp contDiffAt_const).smulRight hs)
  exact (contDiffAt_ringInverse ℝ (pinned_unit b h hz).unit).comp Z ht

lemma base_smooth (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) :
    ContDiffAt ℝ ∞ (baseSolve b) Z :=
  (contDiffAt_ringInverse ℝ hi.unit).comp Z (both_smooth b h hz)

end Tangential.PhaseSolve
