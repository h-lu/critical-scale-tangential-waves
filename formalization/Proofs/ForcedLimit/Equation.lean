module
public import Proofs.ForcedPeak.Ambient

/-! Vanishing normalized error gives the ordinary frozen weak equation. -/
@[expose] public noncomputable section
namespace Tangential.ForcedLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H E J M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}


def Quiet (g : Geometry) (H Z E : Steps) (V F : Solutions) :=
  ∀ n, ∀ q ∈ cover g (H n), |Z n * TubeLap.op (H n) (V n) (F n) (chart g (H n) q)| ≤ E n

variable (d : TubeLimit.Center g H Y y)
  (w : ∀ n, Control g (H n) (V n) (F n) b (Y n) (Z n))
  (he : Tendsto E atTop (𝓝 0)) (hq : Quiet g H Z E V F)
include d w he hq

lemma operator_limit (P : Wall.Layer.Patch g) (ρ : ℝ) :
    Follows (fun n => operator g ρ (H n) (Y n) (V n) (waves P ρ H Y Z F n)) 0 := by
  intro p X hx
  let x n := slot ρ (H n) (Y n) (X n)
  have hr : Tendsto (fun n => Z n * TubeLap.op (H n) (V n) (F n)
      (chart g (H n) (x n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [slot_mem d ρ hx] with n hn
    exact hq n _ hn
  have ht := (((metric_limit d ρ hx).pow 2).div_const (ρ^2)).mul hr
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [slot_mem d ρ hx] with n hn
  dsimp only [waves,x]
  rw [wave_equation P (w n).reg hn]
  ring

variable (hf : First (waves P ρ H Y Z F) f) (hv : Follows (potentials g ρ H Y V) v)
include hf hv

lemma divergence_limit :
    Follows (fun n => ModeWeak.divergence (metric g ρ (H n) (Y n)) (waves P ρ H Y Z F n))
      (v*f) := by
  intro p X hx
  have hm := metric_limit d ρ hx
  have h₁ := (hm.mul (normal_limit d ρ hx)).mul (hf.normal p X hx)
  have h₂ := (ModeScale.drift_limit d ρ hx).mul (hf.tangent p X hx)
  have h₃ := ((hm.pow 2).mul (hv p X hx)).mul (hf.value p X hx)
  have h₄ := operator_limit d w he hq P ρ p X hx
  have h := ((h₁.add h₂).add h₃).sub h₄
  simp only [Pi.zero_apply,one_mul,zero_mul,zero_add,one_pow,sub_zero] at h
  exact h.congr fun n => (ModeWeak.identity d.geo (ForcedPeak.smooth_waves P w ρ n)
    (V n) ρ (H n) (Y n) (X n)).symm

lemma weak (hp : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ p, v p * f p * φ p) =
      -(∫ p, dx f p * dx φ p) - (∫ p, dy f p * dy φ p) :=
  ModeWeak.weak (ForcedPeak.smooth_waves P w ρ) (fun n => metric_smooth d.geo ρ (H n) (Y n))
    (fun _ _ h => metric_limit d ρ h) hf (divergence_limit d w he hq hf hv) hp hk

end Tangential.ForcedLimit
