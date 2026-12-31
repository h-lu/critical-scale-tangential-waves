module
public import Proofs.PhaseRadial.Flux

/-! Transport of the two first Fourier modes by the phase of a nonzero action vector. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

def cosine (Z : Pt) := turn b (angle Z) (b.modeVec 1)
def sine (Z : Pt) := turn b (angle Z) (b.modeVec (-1))

lemma turn_inner (α : ℝ) (x y : H c.LStar) :
    ⟪turn b α x,b.R (turn b α y)⟫ = ⟪x,b.R y⟫ := by
  rw [turn,b.act_R,b.act_inner]

lemma cosine_eq (Z : Pt) :
    cosine b Z = cos (angle Z) • b.modeVec 1 + sin (angle Z) • b.modeVec (-1) := by
  rw [cosine,← b.R_tone,← b.R_tone,turn,← b.act_R,← turn,cos_turn,map_add,map_smul,map_smul]

lemma sine_eq (Z : Pt) :
    sine b Z = cos (angle Z) • b.modeVec (-1) - sin (angle Z) • b.modeVec 1 := by
  rw [sine,← b.R_tone,← b.R_tone,turn,← b.act_R,← turn,sin_turn,map_sub,map_smul,map_smul]

lemma sine_smooth (hp : 0 < action Z) : ContDiffAt ℝ ∞ (sine b) Z := by
  obtain ⟨a,d⟩ := angular_pair hp
  rw [show sine b = fun Z =>
      cos (angle Z) • b.modeVec (-1) - sin (angle Z) • b.modeVec 1 from funext (sine_eq b)]
  exact (a.contDiffAt.smul contDiffAt_const).sub (d.contDiffAt.smul contDiffAt_const)

lemma direction (hp : 0 < action Z) (α : ℝ) :
    cos (angle (spin α Z)) = cos (α+angle Z) ∧ sin (angle (spin α Z)) = sin (α+angle Z) := by
  have hh : polar (action Z) (angle (spin α Z)) = polar (action Z) (α+angle Z) := by
    have he := represent (spin α Z)
    rw [spin_act] at he
    rw [he,← spin_polar,represent]
  have hn := (sqrt_pos.mpr (mul_pos two_pos hp)).ne'
  exact ⟨mul_left_cancel₀ hn (congrArg Prod.fst hh),mul_left_cancel₀ hn (congrArg Prod.snd hh)⟩

lemma sine_spin (hp : 0 < action Z) (α : ℝ) :
    sine b (spin α Z) = turn b α (sine b Z) := by
  rw [sine_eq,(direction hp α).1,(direction hp α).2,sine,compose,← b.R_tone,← b.R_tone,
    turn,← b.act_R,← turn,sin_turn,map_sub,map_smul,map_smul]

lemma resonance_eq (Z : Pt) (x : H c.LStar) :
    b.resonance (b.R x) = ⟪cosine b Z,b.R x⟫ • cosine b Z + ⟪sine b Z,b.R x⟫ • sine b Z := by
  rw [cosine_eq,sine_eq,inner_add_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  change ⟪b.modeVec 1,b.R x⟫ • b.modeVec 1 + ⟪b.modeVec (-1),b.R x⟫ • b.modeVec (-1) = _
  conv_lhs => rw [← one_smul ℝ (_+_),← cos_sq_add_sin_sq (angle Z)]
  module

lemma at_ray (hj : 0 < j) : sine b (polar j 0) = b.modeVec (-1) := by
  have he := represent (polar j 0)
  rw [act_eq hj.le] at he
  have hn := (sqrt_pos.mpr (mul_pos two_pos hj)).ne'
  have hc : cos (angle (polar j 0)) = cos 0 := mul_left_cancel₀ hn (congrArg Prod.fst he)
  have hs : sin (angle (polar j 0)) = sin 0 := mul_left_cancel₀ hn (congrArg Prod.snd he)
  rw [sine_eq,hc,hs,cos_zero,sin_zero,one_smul,zero_smul,sub_zero]

end Tangential.PhaseRadial
