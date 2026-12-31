module
public import Proofs.ModeWeak.Coefficients

/-! The nonzero mode limit solves the frozen weak equation for the given section. -/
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

variable {w : Field}
variable (P : Wall.Layer.Patch g) {E : Steps} {D : ℕ → Double}
  (d : TubeLimit.Center g H Y y) (hρ : 0 < ρ)
  (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n))
  (modes : ∀ n, TubeSource.ClassicalMode g (H n) (R₀ n) (W n) (E n) (D n) (U n))
  (e : Tests g ρ H Y W R₀ (Deformation.potential cell w) R) (he : Tendsto E atTop (𝓝 η))
  (hf : First (waves P ρ H Y Z U) f)
include d hρ v modes e he hf

theorem limit (hc : cell.Planar) (hw : Matched (cell.U w)) (hr : Direction cell w R)
    (hz : f ≠ 0) : WeakZero cell w R η (jet f,jet (reflect R f)) := by
  obtain ⟨hv,hr'⟩ := coefficients hc hw hr
  have ha := ambient P d.small hρ v hf
  have hf' := member hf.regular (ModeIntegral.strip P d.small hρ v hf)
  have hp := mul_pos (half_pos b.apos) (inv_pos.mpr hρ)
  have hf₁ := hf'.form hp
  have hf₂ := (hf'.reflected hp hr' (e.axis.regular_proj d.small ha)).form hp
  refine restore hf₁ hf₂ hr' hr.2.2.1 hv
    (fun h => hz ((hf.regular.continuous.ae_eq_iff_eq volume continuous_zero).mp h)) ?_
  intro φ hφ hk
  exact tested_pairing hf₁ hf₂ hr' hr.2.2.1 hv (e.continuous d.small ha) hf.regular.continuous
    hφ hk (tested P d hρ v modes e he hf hφ hk)

end Tangential.ModeWeak
