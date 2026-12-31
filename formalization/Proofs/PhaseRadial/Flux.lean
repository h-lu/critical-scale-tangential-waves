module
public import Proofs.PhaseRadial.Equation
public import Proofs.Interface.Origin

/-! The kinetic identity and its radial derivative in critical coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma invariant_kinetic (x : H c.LStar) (α : ℝ) : b.kinetic (turn b α x) = b.kinetic x := by
  rw [Frame.kinetic,turn,b.act_R,b.act_angular,b.act_inner]
  rfl

lemma Q_apply (Z : Pt) (x : H c.LStar) :
    Q b Z x = speed c Z * (2 * ⟪b.R x,b.angularOp (disk b Z)⟫) / (c.kStar*tau) := by
  rw [Q,forcing,real_inner_smul_left,real_inner_comm]
  conv_rhs => rw [← b.lines.critical_period]
  ring

include h

lemma leading_flux (hz : action Z < c.jMax) :
    speed c Z * b.kinetic (disk b Z) / (c.kStar*tau) = action Z := by
  have hj : action Z ∈ Ico 0 c.jMax := ⟨act _,hz⟩
  have hm := b.angular_mass (x:=center b (action Z)) (by
    rw [centered b h hj]; exact PhaseDisk.core h hj)
  rw [centered b h hj] at hm
  rw [disk,invariant_kinetic,speed]
  have he := h.kinetic hj
  rw [hm] at he
  exact (by ring : c.k (action Z) * b.kinetic (center b (action Z)) / (c.kStar*tau) =
    c.k (action Z) * (c.kStar⁻¹*b.kinetic (center b (action Z))) / tau).trans he

lemma inertia_eq (hz : action Z < c.jMax) :
    inertia c Z = b.kinetic (disk b Z) / (c.kStar*tau) := by
  apply (div_eq_iff (k_pos h hz).ne').mpr
  rw [div_mul_eq_mul_div,mul_comm,leading_flux b h hz]

lemma radial_flux (hz : action Z < c.jMax) :
    Q b Z (E b Z) + delta c Z * inertia c Z = 2*action Z := by
  have hd := ((speed_deriv h hz).fun_mul
    (b.massZ_deriv (disk_deriv b h hz))).div_const (c.kStar*tau)
  rw [initial] at hd
  have he := hd.unique ((action_deriv Z).congr_of_eventuallyEq
    (show (fun t => speed c (dilation Z t) * b.massZ (disk b (dilation Z t)) /
      (c.kStar*tau)) =ᶠ[𝓝 1] fun t => action (dilation Z t) from
        (inside hz).mono fun t ht => leading_flux b h ht))
  rw [Q_apply,inertia_eq b h hz,← he,Frame.massZ,Frame.kinetic]
  ring

end Tangential.PhaseRadial
