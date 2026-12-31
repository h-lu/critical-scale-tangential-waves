module
public import Proofs.CapProject.Test

/-! Contraction estimate for the section equations, with constants independent of the orbit. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

lemma frame_d (y : ℝ) (Z v : Pt) :
    HasDerivAt (fun t : ℝ => (1,y,Z+t • v)) (phaseDir v) 0 := by
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    (by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add Z))

lemma lift_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pt → E}
    (hf : DifferentiableAt ℝ f Z) (v : Pt) :
    HasDerivAt (fun t : ℝ => f (Z+t • v)) (fderiv ℝ f Z v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => Z+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add Z
  have he : DifferentiableAt ℝ f (Z+(0:ℝ) • v) := by simpa using hf
  simpa only [zero_smul,add_zero] using! he.hasFDerivAt.comp_hasDerivAt 0 hl

lemma slice_reg (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ) :
    ContDiffAt ℝ ∞ (fun z => sheet d h (1,y,z)) Z :=
  (sheet_reg hh (CapEmbed.in_zone y hz)).comp Z (f:=fun z => (1,y,z)) (by fun_prop)

lemma slice_d (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ) (v : Pt) :
    fderiv ℝ (fun z => sheet d h (1,y,z)) Z v = col d h (phaseDir v) (1,y,Z) := by
  have ha := frame_d y Z v
  have hp := CapEmbed.in_zone y (Z:=Z+(0:ℝ) • v) (by simpa using hz)
  have hx := ((sheet_reg hh hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f:=fun t : ℝ => (1,y,Z+t • v)) 0 ha
  rw [sheet_d hh hp,zero_smul,add_zero] at hx
  exact (lift_d ((slice_reg hh hz y).differentiableAt (by simp)) v).unique hx

lemma update_reg (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ) (U : Space) :
    ContDiffAt ℝ ∞ (update d h y U) Z :=
  contDiffAt_id.add (constraint_reg (F:=fun z => (1,y,z)) (G:=fun _ => U)
    hh (CapEmbed.in_zone y hz) (by fun_prop) contDiffAt_const)

lemma update_d (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ) (U : Space) (v : Pt) :
    fderiv ℝ (update d h y U) Z v =
      (skew (col d h ex (1,y,Z)) (col d h ey (1,y,Z))+1) • v +
      changeCols d h (1,y,Z) (phaseDir v) (U-sheet d h (1,y,Z)) := by
  have ha : HasDerivAt (fun t : ℝ => Z+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add Z
  have hp := CapEmbed.in_zone y (Z:=Z+(0:ℝ) • v) (by simpa using hz)
  have hd := ha.add (constraint_d (F:=fun t : ℝ => (1,y,Z+t • v)) hh hp
    (frame_d y Z v) (hasDerivAt_const _ U))
  simp only [zero_smul,add_zero] at hd
  refine ((lift_d ((update_reg hh hz y U).differentiableAt (by simp)) v).unique hd).trans ?_
  rw [pair_sub,pair_col hh (CapEmbed.in_zone y hz),neg_smul,add_smul,one_smul,
    show pair d h (1,y,Z) 0 = 0 from by simp [pair,test,skew]]
  abel

def radius (C : ℝ) : ℝ := 1/(16*C)

lemma radius_pos (hc : 0 < C) : 0 < radius C := by unfold radius; positivity

lemma Control.contracts (hc : Control d h C) (hz : action Z ≤ I₀)
    (he : ‖U-sheet d h (1,y,Z)‖ ≤ radius C) :
    ‖fderiv ℝ (update d h y U) Z‖ ≤ 1/2 := by
  have hp := CapEmbed.in_zone y hz
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [update_d hc.valid hz]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have ht := hc.pos
  refine (add_le_add (mul_le_mul_of_nonneg_right (hc.area _ hp) (norm_nonneg _))
    ((hc.change hp v _).trans (mul_le_mul_of_nonneg_left he (by positivity)))).trans_eq ?_
  unfold radius
  field_simp
  ring

end Tangential.CapProject
