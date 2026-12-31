module
public import Proofs.MomentSize.Weighted

/-! The absolute integral of any compact profile moment is controlled by the physical mass. -/
@[expose] public noncomputable section
namespace Tangential.MomentSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall TubeMoment Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {x : H g.Ω} {q : Line}


def amount (T : ℝ) (q : Line) := ∫ t in Ico 0 T, |q t|

lemma amount_nonneg (T : ℝ) (q : Line) : 0 ≤ amount T q :=
  integral_nonneg fun _ => abs_nonneg _

variable (b : Setup g h R) (hr : TubeLap.Profile g h r)
include b hr

lemma amount_le (hf : L g.Ω f) :
    amount g.ell (g.projected h r f) ≤ panelAbs g h (g.tubeField h f) r := by
  have hw := (TubeWeak.weighted b hf hr).abs
  have he : panelAbs g h (g.tubeField h f) r =
      ∫ y in TubeWeak.H g, ∫ s, |Reflection.inner g h (g.tubeField h f) r (y,s)| ∂ν g h := by
    change (∫ p, |Reflection.inner g h (g.tubeField h f) r p| ∂μ (panel g h)) = _
    rw [panel_prod]
    exact integral_prod _ hw
  rw [he]
  apply integral_mono_ae (TubeWeak.integrable b hf hr).abs hw.integral_prod_left
  exact Eventually.of_forall fun _ => abs_integral_le_integral_abs

lemma amount_sq :
    ∃ C : ℝ, ∀ f, L g.Ω f → amount g.ell (g.projected h r f) ^ 2 ≤ C * sqMass g.Ω f := by
  obtain ⟨d,hd,hb⟩ := factor_lower b.geo
  have hp := mul_pos b.pos (sq_pos_of_pos hd)
  refine ⟨(normSq g h r+1)/(h*d^2),fun f hf => ?_⟩
  have hl := (pow_le_pow_left₀ (amount_nonneg _ _) (amount_le (b:=b) hr hf) 2).trans
    (panel_sq b.toTube (b.toTube.pull_l2 hf) (TubeWeak.full b hr))
  have hq : h*d^2 * normSq g h (g.tubeField h f) ≤ sqMass g.Ω f := by
    rw [split_mass b.geo hf]
    exact (Reflection.compare b.toTube hf hd (hb h)).1.trans
      (le_add_of_nonneg_right (mass_sq_nonneg _ _))
  have hr0 : 0 ≤ normSq g h r + 1 := add_nonneg (nonneg b.toTube _) zero_le_one
  refine hl.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hq hr0]

end Tangential.MomentSize
