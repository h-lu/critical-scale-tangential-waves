module
public import Proofs.PhasePoly.Order

/-! Polynomial approximants and the common error order of the first-order system. -/
@[expose] public noncomputable section
namespace Tangential.PhaseStep
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw PhasePoly
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A D W V R E : ℝ → Data} {K J : ℝ → Point → ℝ} {n : ℕ}
  {a B u v w z e r : Data} {k l m j : Point → ℝ} {t s : ℝ}

structure Trial (g : Geometry) (c : Cells) (A D : ℝ → Data) (K : ℝ → Point → ℝ)
    (W V : ℝ → Data) : Prop where
  metric : Multipliers g c A
  upper : Multipliers g c D
  speed : PhasePoly.Rates g c K
  profile : Profiles g c W
  momentum : Profiles g c V

structure Errors (g : Geometry) (c : Cells) (A D : ℝ → Data) (K : ℝ → Point → ℝ)
    (W V : ℝ → Data) (n : ℕ) (E R : ℝ → Data) (J : ℝ → Point → ℝ) : Prop where
  gap : Error (band g c) (Regular g c) n (fun t => PhaseLaw.gap t (A t) (K t) (W t) (V t)) 0 E
  force : Error (band g c) (Regular g c) n
    (fun t => PhaseLaw.force t (A t) (D t) (K t) (W t) (V t)) 0 R
  flux : Error (band g c) (Freq g c) n (fun t => PhaseLaw.flux (W t) (V t)) PhaseScalar.level J

def Order (g : Geometry) (c : Cells) (A D : ℝ → Data) (K : ℝ → Point → ℝ)
    (W V : ℝ → Data) (n : ℕ) := ∃ E R J, Errors g c A D K W V n E R J

lemma d_level (p : Point) : fderiv ℝ PhaseScalar.level p slow = 0 := by
  have he := (level_smooth p).differentiableAt (by simp)
  have hv : HasDerivAt (fun t : ℝ => (p.1,t,p.2.2)) slow p.2.1 :=
    (hasDerivAt_const p.2.1 _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hd := HasFDerivAt.comp_hasDerivAt (l:=PhaseScalar.level)
    (f:=fun t => (p.1,t,p.2.2)) p.2.1 he.hasFDerivAt hv
  exact hd.unique (hasDerivAt_const p.2.1 (action p.2.2))

variable (hr : Trial g c A D K W V) (he : Errors g c A D K W V n E R J)
include hr he

lemma derivative (hp : p ∈ band g c) (t : ℝ) :
    fderiv ℝ (PhaseLaw.flux (W t) (V t)) p slow = t^n * fderiv ℝ (J t) p slow := by
  have h : PhaseLaw.flux (W t) (V t) =ᶠ[𝓝 p] PhaseScalar.level + t^n • J t := by
    filter_upwards [(hr.profile.value t).family.opened.mem_nhds hp] with q hq
    exact he.flux.eqn t hq
  have hd := ((he.flux.poly.value t).smooth p hp).differentiableAt (by simp)
  rw [h.fderiv_eq,fderiv_add ((level_smooth p).differentiableAt (by simp)) (hd.const_smul _),
    fderiv_const_smul hd,add_apply,d_level,zero_add,smul_apply,smul_eq_mul]

lemma scaled (hp : p ∈ band g c) (t : ℝ) :
    t^n * (mean (R t) (theta (W t)) p + t*fderiv ℝ (J t) p slow -
      mean (theta (V t)) (E t) p) = 0 := by
  have h := PhaseLaw.identity (hr.metric.value t) (hr.upper.value t)
    (hr.speed.value t) (hr.profile.value t) (hr.momentum.value t) hp t
  rw [derivative hr he hp,mean_left (stable g c) (he.force.zero_eq t) hp,mean_const,
    mean_right (stable g c) (he.gap.zero_eq t) hp,mean_comm (theta (V t)),mean_const,
    mean_comm (E t)] at h
  linear_combination h

lemma compatibility (hg : g.Admissible) (hp : p ∈ band g c) :
    mean (R 0) (theta (W 0)) p = mean (theta (V 0)) (E 0) p := by
  have h₁ := (he.force.poly.average hr.profile.angular).continuous hp
  have h₂ := he.flux.poly.derivative hg hp slow
  have h₃ := (hr.momentum.angular.average he.gap.poly).continuous hp
  have h := PhasePoly.remove (h₁.add (continuous_id'.mul h₂) |>.sub h₃) (scaled hr he hp)
  simpa only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,zero_mul,add_zero,sub_eq_zero] using h

end Tangential.PhaseStep
