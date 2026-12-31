module
public import Proofs.PhaseStep.Raise

/-! Existence of a coefficient at every positive order with the original endpoint and sine conditions. -/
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

include h hg

theorem step (hr : Good b g A D K W V n) (hn : 0 < n) (hb : Coeff g c B) (hb0 : Same g c B 0) :
    ∃ l w z, Coefficient g c l w z ∧
      Good b g A (append (n+1) D B) (append n K l) (append n W w) (append n V z) (n+1) := by
  obtain ⟨E,R,J,he⟩ := hr.order
  have hs := admissible b h hg hr.trial hr.start hr.constant he
  obtain ⟨w,l,hw⟩ := PhaseScale.solve b h hg hs
  have h₀ := zeros b h hg hr.trial hr.start hr.constant he
  have hek := he.gap.poly.value 0
  have hl : Same g c l 0 := fun p hp hz => (hw.start p hp hz).2
  have hw' : Same g c w 0 := fun p hp hz => (hw.start p hp hz).1
  have hc : Coefficient g c l w (impulse (K 0) l (W 0) w (E 0)) :=
    ⟨hw.freq,hw.family,impulse_reg (hr.trial.speed.value 0) hw.freq
      (hr.trial.profile.value 0) hw.family hek,hl,hw',
      impulse_start hw.family hw' hl h₀.1,hw.gauge⟩
  exact ⟨_,_,_,hc,advance hr he hn hb hb0 hc (cancelled b h hg hr.start hek hw)⟩

end Tangential.PhaseStep
