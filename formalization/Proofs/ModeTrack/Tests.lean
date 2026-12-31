module
public import Proofs.ModeTrack.Run

/-! Identify all limiting coefficients and the normalized nonzero field along the same sequence. -/
@[expose] public noncomputable section
namespace Tangential.ModeTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModePeak ModeWindow ModeWeight ModeCompact ModeScale ModeIntegral
open Reflection ModeAxis ModeLocate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a ρ y s t L B η : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {T : ℕ → Line} {σ : Line}
  {H M Y Z E J D : Steps} {Q : ℕ → Pt} {N : ℕ → ℕ} {U V F G R₀ : Solutions}
  {doubles : ℕ → Double} {f W R : Field} {p : Pt}

namespace Run
variable (e : Run g c A B H U R₀ F J E M doubles b σ T Q)
include e

variable (d : TubeLimit.Center g H (base Q) y) (hs : Tendsto (fun n => (Q n).2) atTop (𝓝 s))
  (hη : η ∈ Icc (0:ℝ) 1) (he : Tendsto E atTop (𝓝 η))
  (hw : LocalSmooth (TubeLimit.seen g A H (base Q) U) W)
  (hf : First (ModeWindow.normalized P H F Q) f)

include d hw in
lemma tests : Matched (c.U W) ∧ ∃ R, Direction c W R ∧
    Tests g (g.b c y) H (base Q) (fields g H U J) R₀ (Deformation.potential c W) R := by
  obtain ⟨hm,R,hr,hR⟩ := e.sections.2.2 id strictMono_id y (base Q) d.center W hw
  have hρ := positive e.geo e.planar.1 y
  have hv := (ModeWeak.coefficients e.planar hm hr).1
  exact ⟨hm,R,hr,ModeAxis.tests d hρ e.step e.setup e.sections b.Cpos
    (fun n => (e.peaks.reg n).walls) (fun n => (e.modes n).potential) hR
    (ModeAxis.limit d e.planar.1 e.upper e.eigen hw) (ModeWeak.continuous_potential hv)⟩

include hf in
lemma first (ρ : ℝ) :
    First (waves P ρ H (base Q) (inverse g H F Q) F) (dilate f ρ⁻¹) :=
  dilate_first hf (fun n => ((e.peaks.samples n).window_smooth P).differentiable (by simp)) ρ

include hs hf in
lemma nonzero (hρ : 0 < ρ) : dilate f ρ⁻¹ ≠ 0 := by
  intro h0
  have hh := congrFun h0 (ρ*s,0)
  rw [dilate,inv_mul_cancel_left₀ hρ.ne',mul_zero,e.peaks.nonzero P hs hf] at hh
  exact one_ne_zero hh

include d hs hη he hf in
lemma frozen (hm : Matched (c.U W)) (hr : Direction c W R) (hρ : 0 < ρ)
    (ht : Tests g ρ H (base Q) (fields g H U J) R₀ (Deformation.potential c W) R) :
    ModeReverse.Limit c W R η (dilate f ρ⁻¹) := by
  have hk := e.first hf ρ
  have hv := e.peaks.samples
  have hu := ModeWeak.member hk.regular (ModeIntegral.strip P d.small hρ hv hk)
  have ha := mul_pos (half_pos b.apos) (inv_pos.mpr hρ)
  have hR := (ModeWeak.coefficients e.planar hm hr).2
  have hq := ht.axis.regular_proj d.small (ambient P d.small hρ hv hk)
  exact ⟨e.planar,hm,hr,hη,⟨_,ha,hu,hu.reflected ha hR hq⟩,
    ModeWeak.limit P d hρ hv e.modes ht he hk e.planar hm hr (e.nonzero hs hf hρ)⟩

end Run

end Tangential.ModeTrack
