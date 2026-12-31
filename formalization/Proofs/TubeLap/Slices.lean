module
public import Proofs.TubeLap.Chain

/-! First and second derivatives on the two coordinate curves of the scaled tube. -/
@[expose] public noncomputable section
namespace Tangential.TubeLap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure

variable {g : Geometry} {h y s : ℝ} {F f : Field} {p : Pt}

def tangent (g : Geometry) (h : ℝ) (p : Pt) := factor g h p • deriv g.γ p.1

lemma tangent_deriv (hg : g.Admissible) (h y s : ℝ) :
    HasDerivAt (fun t => chart g h (t,s)) (tangent g h (y,s)) y := by
  have he := (chart_deriv hg h (y,s)).comp_hasDerivAt y
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s))
  simpa only [apply_matrix,one_smul,zero_smul,add_zero,tangent] using! he

lemma normal_deriv (hg : g.Admissible) (h y s : ℝ) :
    HasDerivAt (fun t => chart g h (y,t)) (h • g.normal y) s := by
  have he := (chart_deriv hg h (y,s)).comp_hasDerivAt s
    ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))
  simpa only [apply_matrix,one_smul,zero_smul,zero_add] using! he

lemma accel (hg : g.Admissible) (h y s : ℝ) :
    HasDerivAt (fun t => tangent g h (t,s))
      (factor g h (y,s) • (-g.curvature y) • g.normal y +
        dx (factor g h) (y,s) • deriv g.γ y) y := by
  have ha := slice_x ((factor_smooth hg h).differentiable (by simp)) (y,s)
  have ht := ((contDiff_infty_iff_deriv.mp hg.smooth).2.differentiable (by simp) y).hasDerivAt
  rw [tangent_slope hg] at ht
  exact ha.smul ht

variable (hg : g.Admissible) (hf : ContDiff ℝ ∞ F)
include hg hf

lemma first_x (h : ℝ) (p : Pt) :
    dx (g.tubeField h F) p =
      factor g h p * fderiv ℝ F (chart g h p) (deriv g.γ p.1) := by
  have he := congrFun (along hf (v:=fun t => tangent g h (t,p.2))
    (fun t => tangent_deriv hg h t p.2)) p.1
  exact he.trans (by rw [tangent,map_smul,smul_eq_mul])

lemma first_y (h : ℝ) (p : Pt) :
    dy (g.tubeField h F) p = h * fderiv ℝ F (chart g h p) (g.normal p.1) := by
  have he := congrFun (along hf (v:=fun _ => h • g.normal p.1) (normal_deriv hg h p.1)) p.2
  exact he.trans (by rw [map_smul,smul_eq_mul])

lemma second_y (h : ℝ) (p : Pt) :
    dy (dy (g.tubeField h F)) p =
      h^2 * Hess F (chart g h p) (g.normal p.1) (g.normal p.1) := by
  have he := twice hf (v:=fun _ => h • g.normal p.1)
    (normal_deriv hg h p.1) (hasDerivAt_const p.2 _)
  exact he.trans (by rw [map_zero,add_zero,map_smul,map_smul,smul_apply,smul_eq_mul,
    smul_eq_mul,sq,mul_assoc])

lemma second_x (h : ℝ) (p : Pt) :
    dx (dx (g.tubeField h F)) p =
      (factor g h p)^2 * Hess F (chart g h p) (deriv g.γ p.1) (deriv g.γ p.1) -
      factor g h p * g.curvature p.1 * fderiv ℝ F (chart g h p) (g.normal p.1) +
      dx (factor g h) p * fderiv ℝ F (chart g h p) (deriv g.γ p.1) := by
  have he := twice hf (v:=fun t => tangent g h (t,p.2)) (fun t => tangent_deriv hg h t p.2)
    (accel hg h p.1 p.2)
  refine he.trans ?_
  simp only [tangent,map_smul,smul_apply,smul_eq_mul,map_add,Prod.mk.eta]
  ring

end Tangential.TubeLap
