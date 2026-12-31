module
public import Proofs.ForcedLimit.Equation

/-! Identify the limiting field of the approximate equation at the physical endpoint. -/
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


lemma frozen (hc : c.Planar) (hw : Matched (c.U W)) (hr : Direction c W R)
    (d : TubeLimit.Center g H Y y) (hp : 0 < ρ)
    (w : ∀ n, Control g (H n) (V n) (F n) b (Y n) (Z n))
    (he : Tendsto E atTop (𝓝 0)) (hq : Quiet g H Z E V F)
    (e : Tests g ρ H Y V R₀ (Deformation.potential c W) R)
    (hf : First (waves P ρ H Y Z F) f) (hz : f ≠ 0) : ModeReverse.Limit c W R 1 f := by
  obtain ⟨hv,hR⟩ := ModeWeak.coefficients hc hw hr
  have ha := ForcedPeak.ambient P d.small hp w hf
  have hu := ModeWeak.member hf.regular (ForcedPeak.strip P d.small hp w hf)
  have hpos := mul_pos (half_pos b.apos) (inv_pos.mpr hp)
  have hm := hu.reflected hpos hR (e.axis.regular_proj d.small ha)
  have h₁ := hu.form hpos
  have h₂ := hm.form hpos
  refine ⟨hc,hw,hr,⟨zero_le_one,le_rfl⟩,⟨_,hpos,hu,hm⟩,
    ModeWeak.restore h₁ h₂ hR hr.2.2.1 hv
      (fun h => hz ((hf.regular.continuous.ae_eq_iff_eq volume continuous_zero).mp h)) ?_⟩
  intro φ hφ hk
  refine ModeWeak.tested_pairing h₁ h₂ hR hr.2.2.1 hv (e.continuous d.small ha)
    hf.regular.continuous hφ hk ?_
  simpa only [sub_self,zero_mul,sub_zero] using weak d w he hq hf e.potential hφ hk

end Tangential.ForcedLimit
