module
public import Proofs.PhaseStep.Undeformed

/-! All three leading errors vanish identically at zero deformation. -/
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

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

variable (ht : Trial g c A D K W V) (hs : Start b g A D K W V)
  (hc : Constant g c A D K W V)
include h hg ht hs hc

omit h hg in
lemma no_gap (t : ℝ) : Same g c (gap t (A t) (K t) (W t) (V t)) 0 := by
  intro p hp hz
  have hd := drift_same hc ht.profile t (hc.profile t) (slow_profile b ht hs hc t) p hp hz
  rw [gap,Pi.sub_apply,hd,Pi.mul_apply,hc.metric t p hp hz,hc.momentum t p hp hz,hs.metric,
    hs.speed,hs.profile,hs.momentum]
  exact congrFun (first_gap b g) p

lemma no_force (t : ℝ) : Same g c (force t (A t) (D t) (K t) (W t) (V t)) 0 := by
  intro p hp hz
  have hd := drift_same hc ht.momentum t (hc.momentum t)
    (slow_momentum b h hg ht hs hc t) p hp hz
  have hh := first_force b h hg hp
  rw [force,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,dn,Pi.mul_apply,dn,potential,Pi.sub_apply,
    Pi.smul_apply,Pi.mul_apply,Pi.mul_apply,hc.metric t p hp hz,hc.upper t p hp hz,
    hc.profile t p hp hz,hd,hs.metric,hs.upper,hs.speed,hs.profile,hs.momentum]
  exact hh

lemma no_flux (t : ℝ) : Same g c (PhaseLaw.flux (W t) (V t)) PhaseScalar.level := by
  intro p hp hz
  have he := mean_slice (hc.momentum t) (theta_slice (ht.profile.value t)
    (ht.profile.value 0) (hc.profile t)) p hp hz
  rw [hs.momentum,hs.profile] at he
  exact he.trans (first_flux b h hg hp)

omit h hg ht hs hc in
lemma vanish {X Y : ℝ → Data} (he : Error (band g c) (Regular g c) n X 0 Y)
    (hz : ∀ t, Same g c (X t) 0) : Same g c (Y 0) 0 := by
  intro p hp h0
  funext s
  apply PhasePoly.remove (n:=n) (he.poly.line_continuous hp s)
  intro t
  have he' := congrFun (he.zero_eq t hp) s
  rw [hz t p hp h0] at he'
  exact he'.symm

lemma zeros (he : Errors g c A D K W V n E R J) :
    Same g c (E 0) 0 ∧ Same g c (R 0) 0 ∧ Same g c (J 0) 0 := by
  refine ⟨vanish he.gap (no_gap b ht hs hc),vanish he.force (no_force b h hg ht hs hc),
    fun p hp hz => ?_⟩
  apply PhasePoly.remove (n:=n) (he.flux.poly.continuous hp)
  intro t
  have ht' := he.flux.eqn t hp
  rw [no_flux b h hg ht hs hc t p hp hz,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht'
  exact (add_eq_left.mp ht'.symm)

end Tangential.PhaseStep
