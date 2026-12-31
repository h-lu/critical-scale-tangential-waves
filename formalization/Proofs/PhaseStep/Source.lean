module
public import Proofs.PhaseStep.Zeros

/-! Reduction of the leading errors to the compatible forced profile problem. -/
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

def driving (k : Point → ℝ) (e r : Data) := (0:Data) - r - scalar k * theta e
def prescribed (u e : Data) (j : Point → ℝ) := mean e (theta u) - j

def target (g : Geometry) (e : Data) (j : Point → ℝ) := prescribed (initial b g) e j

lemma orthogonality (hg : g.Admissible) (hk : Freq g c k) (hu : Regular g c u)
    (he : Regular g c e) (hr : Regular g c r) (hp : p ∈ band g c)
    (hh : mean r (theta u) p = mean (theta (scalar k * theta u)) e p) :
    mean (driving k e r) (theta u) p = 0 := by
  have ht := stable g c
  rw [mean_left ht ((Coeff.scalar hk).angular hu.angular) hp,PhaseOrbit.mean_scale (hk.inv p hp),
    mean_comm (theta (theta u))] at hh
  have ha := PhaseOrbit.mean_angular ht he.family hu.angular.family hp
  have hz := Regular.zero hg c
  rw [driving,mean_sub ht (hz.sub hr).family (he.angular.scale hk).family hu.angular.family hp,
    mean_sub ht hz.family hr.family hu.angular.family hp,mean_zero,
    PhaseOrbit.mean_scale (hk.inv p hp),hh]
  linear_combination -k p * ha

variable (ht : Trial g c A D K W V) (hs : Start b g A D K W V)
  (hc : Constant g c A D K W V) (he : Errors g c A D K W V n E R J)
include h hg ht hs hc he

lemma admissible :
    Source b g (driving (PhaseScale.rate g c) (E 0) (R 0)) (target b g (E 0) (J 0)) := by
  have hi := initial_regular b h hg
  have hk := rate_freq h hg
  have ha := he.gap.poly.value 0
  have hb := he.force.poly.value 0
  have hj := he.flux.poly.value 0
  refine ⟨((Regular.zero hg c).sub hb).sub (ha.angular.scale hk),
    (Freq.mean ha hi.angular).sub hj,fun p hp hz => ?_,fun p hp => ?_,fun p hp hz => ?_⟩
  · rw [target,prescribed,Pi.sub_apply,mean_axis _ _ hz,axis_error he hp hz,sub_zero]
  · have hh := compatibility ht he hg hp
    rw [hs.profile,hs.momentum] at hh
    exact orthogonality hg hk hi ha hb hp hh
  obtain ⟨h₁,h₂,h₃⟩ := zeros b h hg ht hs hc he
  have hz' := theta_zero_slice ha h₁ p hp hz
  have hm := mean_slice h₁ (v:=0) (w:=theta (initial b g)) (z:=theta (initial b g))
    (fun _ _ _ => rfl) p hp hz
  simp only [driving,target,prescribed,Pi.sub_apply,Pi.mul_apply,h₂ _ hp hz,h₃ _ hp hz,
    hz',Pi.zero_apply,mul_zero,sub_zero,hm,mean_zero,and_self]

end Tangential.PhaseStep
