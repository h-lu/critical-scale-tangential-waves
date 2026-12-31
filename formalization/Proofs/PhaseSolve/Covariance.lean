module
public import Proofs.PhaseSolve.Operator

/-! Rotation invariance of the two-mode correction and the scalar pivot. -/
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

lemma cos_spin (hp : 0 < action Z) (α : ℝ) :
    cosine b (spin α Z) = turn b α (cosine b Z) := by
  rw [cosine_eq,(direction hp α).1,(direction hp α).2,cosine,compose,← b.R_tone,← b.R_tone,
    turn,← b.act_R,← turn,cos_turn,map_add,map_smul,map_smul]

lemma projection (α : ℝ) (y : H c.LStar) :
    b.resonance (b.R (turn b α y)) = turn b α (b.resonance (b.R y)) := by
  let X := polar 1 0
  have hp : 0 < action X := by unfold X; rw [act_eq zero_le_one]; exact one_pos
  rw [resonance_eq b (spin α X),resonance_eq b X,cos_spin b hp,sine_spin b hp,
    turn_inner,turn_inner,map_add,map_smul,map_smul]

include h

lemma both_spin (hz : action Z < c.jMax) (α : ℝ) (y : H c.LStar) :
    both b (spin α Z) (turn b α y) = turn b α (both b Z y) := by
  rw [both_apply,both_apply,L_spin b h hz,projection,map_add]

lemma unit_spin (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) (α : ℝ) :
    IsUnit (both b (spin α Z)) := by
  have ht (α : ℝ) : IsUnit (turn b α) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    have he : Function.RightInverse (turn b (-α)) (turn b α) := turn_inv b α
    have hl : Function.LeftInverse (turn b (-α)) (turn b α) := by
      intro x; rw [compose,neg_add_cancel,zero]
    exact ⟨hl.injective,he.surjective⟩
  have he : both b (spin α Z) = turn b α * both b Z * turn b (-α) := by
    apply ContinuousLinearMap.ext
    intro x
    change both b (spin α Z) x = turn b α (both b Z (turn b (-α) x))
    rw [← both_spin b h hz,turn_inv]
  rw [he]
  exact ((ht α).mul hi).mul (ht _)

lemma base_spin (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) (α : ℝ) (f : H c.LStar) :
    baseSolve b (spin α Z) (turn b α f) = turn b α (baseSolve b Z f) := by
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp (unit_spin b h hz hi α)).1
  rw [baseSolve,baseSolve,both_spin b h hz,invert hi,invert (unit_spin b h hz hi α)]

lemma factor_spin (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) (α : ℝ) :
    factor b (spin α Z) = factor b Z := by
  rw [factor,factor,response,response,forcing_spin b h hz,base_spin b h hz hi,Q_spin b h hz,
    inertia,inertia,speed,speed,spin_act]

end Tangential.PhaseSolve
