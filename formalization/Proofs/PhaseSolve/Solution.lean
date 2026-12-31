module
public import Proofs.PhaseSolve.Correction

/-! A pointwise phase-fixed solution and agreement of its two formulas on their overlap. -/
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

def solution (Z : Pt) (f : H c.LStar) :=
  if action Z = 0 then baseSolve b Z f else pinSolve b Z f

lemma solution_pos (hp : 0 < action Z) (f : H c.LStar) :
    solution b Z f = pinSolve b Z f := ite_eq_right hp.ne'

lemma solution_origin (f : H c.LStar) : solution b 0 f = baseSolve b 0 f :=
  ite_eq_left act_zero

lemma solution_zero (Z : Pt) : solution b Z 0 = 0 := by
  unfold solution
  split <;> exact map_zero _

include h

lemma solved (hz : action Z ∈ Ioo 0 c.jMax) (hf : Ready b Z f H₀) :
    Fixed b Z f H₀ (solution b Z f) := by
  have he : L b Z (solution b Z f) +
      ⟪PhaseRadial.sine b Z,b.R (solution b Z f)⟫ • PhaseRadial.sine b Z = f := by
    change pinnedOp b Z (solution b Z f) = f
    rw [solution_pos b hz.1,pinSolve,invert (pinned_unit b h hz)]
  have hh := congrArg (fun x => ⟪x,b.R (null b Z)⟫) he
  simp only [inner_add_left,L_green b Z _ (null b Z),null_eq b h hz,inner_zero_right,
    zero_add,real_inner_smul_left,hf.phase] at hh
  have hs := (mul_eq_zero.mp hh).resolve_right (null_pair b h hz)
  rw [hs,zero_smul,add_zero] at he
  exact ⟨he,recover_flux b h hz hf he,hs⟩

lemma agreement (hz : action Z ∈ Ioo 0 c.jMax) (hi : IsUnit (both b Z)) (hn : factor b Z ≠ 0)
    (hf : Ready b Z f H₀)
    (hr : action Z * r * factor b Z = H₀ - Q b Z (baseSolve b Z f)) :
    solution b Z f = baseSolve b Z f + r • gain b Z :=
  fixed_unique b h hz (solved b h hz hf) (correction b h hz hi hn hf hr)

lemma solution_spin (hz : action Z < c.jMax) (α : ℝ) (f : H c.LStar) :
    solution b (spin α Z) (turn b α f) = turn b α (solution b Z f) := by
  rcases (act Z).eq_or_lt with he|hp
  · rw [solution,solution,spin_act,ite_eq_left he.symm,ite_eq_left he.symm]
    exact base_spin b h hz (by rw [PhaseDisk.origin.mp he.symm,both_zero b h]; exact b.augmented_unit)
      α f
  have hj : action Z ∈ Ioo 0 c.jMax := ⟨hp,hz⟩
  have hj' : action (spin α Z) ∈ Ioo 0 c.jMax := by rwa [spin_act]
  have ht (x : H c.LStar) :
      pinnedOp b (spin α Z) (turn b α x) = turn b α (pinnedOp b Z x) := by
    rw [pinnedOp,pin_apply,pinnedOp,pin_apply,sine_spin b hp,turn_inner,map_add,map_smul,
      equivariant b h hz,ratio,ratio,spin_act,op_turn]
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp (pinned_unit b h hj')).1
  rw [solution_pos b hj'.1,solution_pos b hp,pinSolve,pinSolve,ht,invert (pinned_unit b h hj'),
    invert (pinned_unit b h hj)]

end Tangential.PhaseSolve
