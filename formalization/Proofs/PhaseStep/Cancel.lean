module
public import Proofs.PhaseStep.Update

/-! Simultaneous cancellation of the three leading errors by a single phase correction. -/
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

lemma impulse_flux (hk : Freq g c k) (hl : Freq g c l)
    (hu : Regular g c u) (hw : Regular g c w) (he : Regular g c e) (hp : p ∈ band g c)
    (hf : PhaseModel.variation (k p) (l p) u w p = prescribed u e j p) :
    (j + changeFlux u (scalar k * theta u) w (impulse k l u w e)) p = 0 := by
  have ht := stable g c
  rw [Pi.add_apply,changeFlux,Pi.add_apply,impulse,
    mean_sub ht (transport_reg hk hl hu hw).family he.family hu.angular.family hp,
    transport,mean_add ht (hu.angular.scale hl).family (hw.angular.scale hk).family
      hu.angular.family hp,PhaseOrbit.mean_scale (hl.inv _ hp),PhaseOrbit.mean_scale (hk.inv _ hp),
    PhaseOrbit.mean_scale (hk.inv _ hp),mean_comm (theta w)]
  rw [PhaseModel.variation,prescribed,Pi.sub_apply] at hf
  linear_combination hf

structure Cancel (g : Geometry) (c : Cells) (B : Data) (k : Point → ℝ)
    (u v e r : Data) (j l : Point → ℝ) (w z : Data) : Prop where
  gap : EqOn (e + changeGap k l u w z) 0 (band g c)
  force : EqOn (r + changeForce B k l u v w z) 0 (band g c)
  flux : EqOn (j + changeFlux u v w z) 0 (band g c)

variable (hs : Start b g A D K W V) (he : Regular g c e)
  (hw : Correction b g (driving (PhaseScale.rate g c) e r) (target b g e j) w l)
include h hg hs he hw

lemma cancelled : Cancel g c (D 0) (K 0) (W 0) (V 0) e r j l w
    (impulse (K 0) l (W 0) w e) := by
  have hk := rate_freq h hg
  have hu := initial_regular b h hg
  rw [hs.upper,hs.speed,hs.profile,hs.momentum,first]
  refine ⟨?_,fun p hp => impulse_force hk hw.freq hu hw.family he hp (hw.equation p hp),
    fun p hp => impulse_flux hk hw.freq hu hw.family he hp (hw.flux p hp)⟩
  rw [impulse_gap]
  exact fun _ _ => rfl

end Tangential.PhaseStep
