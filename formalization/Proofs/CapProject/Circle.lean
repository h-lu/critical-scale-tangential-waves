module
public import Proofs.CapProject.Implicit
public import Proofs.CylColumns.Profiles

/-! Periodic coordinates and the exact orthogonality predicate of the frozen problem. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

def read (d : Built g c A I₀) (h : ℝ) (w : Field) (t : ℝ) :=
  toSpace (d.approx.X g h w t)

lemma read_period (d : Built g c A I₀) (hh : 0 < h) (w : Field) :
    Function.Periodic (read d h w) (g.ell/h) := by
  have he (t s : ℝ) : d.approx.u₁ g h w (t + g.ell/h) s = d.approx.u₁ g h w t s := by
    rw [Approximation.u₁,Approximation.u₁,mul_add,mul_div_cancel₀ _ hh.ne',
      show g.tube (h*t+g.ell) (h*s) = g.tube (h*t) (h*s) from d.geo.frame.tube_period _ _]
  intro t
  have hv (s : ℝ) : deriv (fun z => d.approx.u₁ g h w z s) (t+g.ell/h) =
      deriv (fun z => d.approx.u₁ g h w z s) t := by
    rw [← deriv_comp_add_const]
    simp_rw [he]
  have hx : d.approx.X g h w (t + g.ell/h) = d.approx.X g h w t := by
    refine Prod.ext (funext (he t)) (funext fun s => ?_)
    simp only [Approximation.X,hv,Approximation.metric,mul_add,mul_div_cancel₀ _ hh.ne',
      d.geo.frame.curvature_period (h*t)]
  exact congrArg toSpace hx

lemma sheet_period (d : Built g c A I₀) (h y : ℝ) (z : Pt) :
    sheet d h (1,y+g.ell,z) = sheet d h (1,y,z) := by
  have hm := CylColumns.per_V d h
  refine Prod.ext (congrArg pack (funext fun s => d.periodW h 1 y s z))
    (congrArg pack (funext fun s => ?_))
  simpa only [yShift,Prod.mk_add_mk,add_zero] using! hm (1,y,s,z)

lemma col_period (d : Built g c A I₀) (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ) (v : Pt) :
    col d h (phaseDir v) (1,y+g.ell,Z) = col d h (phaseDir v) (1,y,Z) := by
  rw [← slice_d hh hz,← slice_d hh hz]
  simp_rw [sheet_period]

lemma constraint_period (d : Built g c A I₀) (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ)
    (U : Space) : constraint d h (1,y+g.ell,Z) U = constraint d h (1,y,Z) U := by
  rw [constraint,constraint,sheet_period,pair,pair,
    show ex = phaseDir (1,0) from rfl,show ey = phaseDir (0,1) from rfl,
    col_period d hh hz,col_period d hh hz]

lemma periodic {S : ℝ → Space} {Z : ℝ → Pt}
    (hh : d.Valid h) (hu : Unique d h r) (hs : Function.Periodic S (g.ell/h))
    (hz : ∀ t, action (Z t) < I₀) (he : ∀ t, ‖S t-sheet d h (1,h*t,Z t)‖ < r)
    (hf : ∀ t, constraint d h (1,h*t,Z t) (S t) = 0) : Function.Periodic Z (g.ell/h) := by
  intro t
  have h₁ := (he (t+g.ell/h)).le
  have h₂ := hf (t+g.ell/h)
  have ht := (hz (t+g.ell/h)).le
  rw [hs t,mul_add,mul_div_cancel₀ _ hh.1.ne',sheet_period] at h₁
  rw [hs t,mul_add,mul_div_cancel₀ _ hh.1.ne',constraint_period d hh ht] at h₂
  exact hu _ _ _ _ (hz t).le ht (he t).le h₁ (hf t) h₂

lemma original {f : Field} (hh : d.Valid h) (hx : squarePair (d.approx.X g h f t))
    (hz : action Z ≤ I₀) :
    (let E := d.approx.column g h 1 (h*t) Z
     let D := d.approx.X g h f t - d.approx.sectionAt g h 1 (h*t) Z
     omega (E (1,0)) D = 0 ∧ omega (E (0,1)) D = 0) ↔
      constraint d h (1,h*t,Z) (read d h f t) = 0 := by
  have hp := CapEmbed.in_zone (h*t) hz
  have hr := difference hx (sheet_sq hh hp)
  dsimp only
  rw [← skew_eq (PhaseSection.square d hh hp _) hr,← skew_eq (PhaseSection.square d hh hp _) hr,
    CapSpace.pair_sub hx (sheet_sq hh hp),← col_eq hh hp,← col_eq hh hp,
    constraint,pair,test_zero]
  rfl

end Tangential.CapProject
