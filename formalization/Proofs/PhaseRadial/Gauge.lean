module
public import Proofs.PhaseRadial.Modes

/-! The radial variation preserves the centered sine condition. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma scaled_polar (Z : Pt) (ht : 0 < r) :
    polar (action (dilation Z r)) (angle Z) = dilation Z r := by
  rw [action_dilation,polar,show 2*(r^2*action Z) = r^2*(2*action Z) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq ht.le,← smul_smul]
  exact congrArg (r • ·) (represent Z)

include h

lemma no_sine (hj : j ∈ Ico 0 c.jMax) : ⟪b.modeVec (-1),b.R (center b j)⟫ = 0 := by
  have he : b.act .reverse (center b j) = center b j := by
    rw [← b.angles_even,centered b h hj]
    rcases hj.1.eq_or_lt with he|hp
    · rw [← he]; simp [Cells.F,EvenZ,liftLine]
    have hh : j ∈ Ioo 0 c.jMax := ⟨hp,hj.2⟩
    rw [ActionData.angular hh]
    intro s t
    rw [stretch_apply,stretch_apply,mul_neg]
    exact (h.planar.wave (h.physical hh).1).2.2.2.1 s _
  exact Frame.even_mode_zero (b:=b) (y:=b.R (center b j)) (by rw [← b.act_R,he])

lemma E_gauge (hz : action Z < c.jMax) :
    ⟪sine b Z,b.R (E b Z)⟫ = 0 := by
  have hd := ((innerSL ℝ (sine b Z)).comp b.R).hasFDerivAt.comp_hasDerivAt 1
    (disk_deriv b h hz)
  refine hd.unique ((hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [inside hz,lt_mem_nhds one_pos] with t ht ht'
  have hj : action (dilation Z t) ∈ Ico 0 c.jMax := ⟨act _,ht⟩
  have he := PhaseDisk.value b h hj (angle Z)
  rw [scaled_polar Z ht'] at he
  change ⟪sine b Z,b.R (disk b (dilation Z t))⟫ = 0
  rw [he,sine,turn_inner,no_sine b h hj]

lemma forcing_spin (hz : action Z < c.jMax) (α : ℝ) :
    forcing b (spin α Z) = turn b α (forcing b Z) := by
  rw [forcing,forcing,speed,speed,spin_act,equivariant b h hz,turn,b.act_angular,map_smul]

lemma Q_spin (hz : action Z < c.jMax) (α : ℝ) (x : H c.LStar) :
    Q b (spin α Z) (turn b α x) = Q b Z x := by
  rw [Q,Q,forcing_spin b h hz,turn_inner]

end Tangential.PhaseRadial
