module
public import Proofs.PhaseStep.Source

/-! The momentum correction and the two cancellations in the differential equations. -/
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

def impulse (k l : Point → ℝ) (u w e : Data) := transport k l u w - e

lemma transport_reg (hk : Freq g c k) (hl : Freq g c l)
    (hu : Regular g c u) (hw : Regular g c w) :
    Regular g c (transport k l u w) :=
  (hu.angular.scale hl).add (hw.angular.scale hk)

lemma impulse_reg (hk : Freq g c k) (hl : Freq g c l)
    (hu : Regular g c u) (hw : Regular g c w) (he : Regular g c e) :
    Regular g c (impulse k l u w e) := (transport_reg hk hl hu hw).sub he

lemma impulse_start (hw : Regular g c w)
    (hp : Same g c w 0) (hl : Same g c l 0) (he : Same g c e 0) :
    Same g c (impulse k l u w e) 0 := by
  intro p hq hz
  funext s
  simp only [impulse,transport,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,scalar,
    theta_zero_slice hw hp p hq hz,hl p hq hz,he p hq hz,
    Pi.zero_apply,zero_mul,mul_zero,zero_add,sub_zero]

lemma impulse_gap (k l : Point → ℝ) (u w e : Data) :
    e + changeGap k l u w (impulse k l u w e) = 0 := by
  rw [changeGap,impulse]
  abel

lemma theta_sub (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c) :
    theta (u-v) p = theta u p - theta v p := by
  funext s
  have ha := circle (stable g c) (hu.sub hv).family hp s 0
  have hb := (circle (stable g c) hu.family hp s 0).sub (circle (stable g c) hv.family hp s 0)
  rw [sweep_zero] at ha hb
  exact ha.unique hb

lemma impulse_theta (hk : Freq g c k) (hl : Freq g c l)
    (hu : Regular g c u) (hw : Regular g c w) (he : Regular g c e) (hp : p ∈ band g c) :
    theta (impulse k l u w e) p =
      (scalar l * theta (theta u) + scalar k * theta (theta w) - theta e) p := by
  rw [impulse,theta_sub (transport_reg hk hl hu hw) he hp,transport]
  change step (vector p) (scalar l*theta u + scalar k*theta w) p - _ = _
  rw [step_add (hu.angular.scale hl) (hw.angular.scale hk) hp]
  change theta (scalar l*theta u) p + theta (scalar k*theta w) p - _ = _
  rw [(Coeff.scalar hl).angular hu.angular hp,(Coeff.scalar hk).angular hw.angular hp]
  rfl

lemma impulse_force (hk : Freq g c k) (hl : Freq g c l)
    (hu : Regular g c u) (hw : Regular g c w) (he : Regular g c e) (hp : p ∈ band g c)
    (hf : ∀ s, PhaseModel.linear (k p) (l p) B u w p s = driving k e r p s) :
    (r + changeForce B k l u (scalar k * theta u) w (impulse k l u w e)) p = 0 := by
  funext s
  have hf' := hf s
  simp only [changeForce,transport,PhaseModel.linear,driving,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Pi.mul_apply,scalar,Pi.zero_apply,
    impulse_theta hk hl hu hw he hp,(Coeff.scalar hk).angular hu.angular hp] at hf' ⊢
  linear_combination hf'

end Tangential.PhaseStep
