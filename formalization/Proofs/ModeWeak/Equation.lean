module
public import Proofs.ModeWeak.Flux

/-! The normal flux and the projected source pass to the weak limit in cell coordinates. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {k : ℝ} {B K : ℝ} {A : ℝ → Field} {m : ℕ}

variable {R₀ : Solutions}
variable {φ ψ : Field} {L : ℝ} {b : ModePeak.Bounds L}

variable (P : Wall.Layer.Patch g) {E : Steps} {D : ℕ → Double}
  (d : TubeLimit.Center g H Y y) (hρ : 0 < ρ)
  (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n))
  (modes : ∀ n, TubeSource.ClassicalMode g (H n) (R₀ n) (W n) (E n) (D n) (U n))
  (e : Tests g ρ H Y W R₀ V R) (he : Tendsto E atTop (𝓝 η))
  (hf : First (waves P ρ H Y Z U) f)
include d hρ v modes e he hf

lemma residual :
    Follows (fun n => divergence (metric g ρ (H n) (Y n)) (waves P ρ H Y Z U n))
      (fun p => V p * f p - (1-η)*term V R f p) := by
  have hs := smooth_waves P v ρ
  have ha := ambient P d.small hρ v hf
  have hq := e.forcing d hρ (fun n => (modes n).setup) ha
  intro p X hx
  have hm := metric_limit d ρ hx
  have h₁ := (hm.mul (normal_limit d ρ hx)).mul (hf.normal p X hx)
  have h₂ := (ModeScale.drift_limit d ρ hx).mul (hf.tangent p X hx)
  have h₃ := ((hm.pow 2).mul (e.potential p X hx)).mul (hf.value p X hx)
  have h₄ := (he.const_sub 1).mul (hq p X hx)
  have hh := ((h₁.add h₂).add h₃).sub h₄
  simp only [one_mul,zero_mul,zero_add,one_pow] at hh
  refine hh.congr' ?_
  filter_upwards [slot_mem d ρ hx] with n hn
  rw [identity d.geo (hs n) (W n)]
  dsimp only [waves]
  rw [ModeScale.equation P (modes n) hρ _ _ hn]
  rfl

theorem tested (hp : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ p, (V p * f p - (1-η)*term V R f p) * φ p) =
      -(∫ p, dx f p * dx φ p) - (∫ p, dy f p * dy φ p) :=
  weak (smooth_waves P v ρ) (fun n => metric_smooth d.geo ρ (H n) (Y n))
    (fun _ _ h => metric_limit d ρ h) hf (residual P d hρ v modes e he hf) hp hk

end Tangential.ModeWeak
