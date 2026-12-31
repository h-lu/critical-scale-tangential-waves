module
public import Proofs.WaveEnergy.Integral

/-! First variation of the energy on the Neumann form space. -/
@[expose] public noncomputable section
namespace Tangential.WaveEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

lemma variation {S : Set Pt} [CompactSpace (↥(closure S))]
    (D : Wall.Domain S) (h : ℝ) (B : Space S)
    {W : ℝ → graph S} {w : ℝ → Space S} {R : graph S} {r : Space S}
    (hW : HasDerivAt W R δ) (hw : HasDerivAt w r δ) :
    HasDerivAt (fun t => energy D h B (W t) (w t))
      (h^2 * (⟪X S (W δ),X S R⟫ + ⟪Wall.Y S (W δ),Wall.Y S R⟫) +
      2 * ⟪includeC D (B*w δ),includeC D r⟫ -
      ⟪includeC D (w δ*w δ),includeC D r⟫) δ := by
  have hx := (X S).hasFDerivAt.comp_hasDerivAt δ hW
  have hy := (Wall.Y S).hasFDerivAt.comp_hasDerivAt δ hW
  have hh := ((hx.inner ℝ hx).add (hy.inner ℝ hy)).const_mul (h^2/2)
  have hp := (includeC D).hasFDerivAt.comp_hasDerivAt δ hw
  have hb := (includeC D).hasFDerivAt.comp_hasDerivAt δ (hw.const_mul B)
  have hc := (includeC D).hasFDerivAt.comp_hasDerivAt δ (hw.mul hw)
  have he := (hh.add (hb.inner ℝ hp)).sub ((hc.inner ℝ hp).div_const 3)
  simp only [Function.comp_apply,map_add,inner_add_left,Pi.mul_apply] at he
  rw [mul_comm r (w δ),exchange D B r (w δ),exchange D (w δ) r (w δ)] at he
  convert he using 1
  · rfl
  have ha := real_inner_comm (X S R) (X S (W δ))
  have hk := real_inner_comm (Wall.Y S R) (Wall.Y S (W δ))
  rw [ha,hk]
  ring

variable (z : Data d h I n)
include z

lemma derivative (δ : ℝ) : deriv ((waves d).energy g A h n I) δ =
    coefficient d h I δ * ⟪direction d h I δ,tangent d h I δ⟫ := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  have hv := variation (Wall.domain d.geo) h (pack g (g.Bh A h))
    ((value_reg z).differentiable (by simp) δ).hasDerivAt
    ((curve_reg z).differentiable (by simp) δ).hasDerivAt
  rw [show (waves d).energy g A h n I = _ from funext (formula z),hv.deriv,weak z,
    value_velocity z,tangent_eq z,load,map_smul,map_add,map_sub,map_smul,map_smul,
    real_inner_smul_left,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    direction]
  have hh := z.pos
  field_simp
  ring

end Tangential.WaveEnergy
