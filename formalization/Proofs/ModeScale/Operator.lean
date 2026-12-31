module
public import Proofs.ModeScale.Metric

/-! Normalized velocity and action. The density factor of the section is retained explicitly. -/
@[expose] public noncomputable section
namespace Tangential.ModeScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact
open Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}

def axis (ρ h y : ℝ) (R : Field) : Field := (√ρ)⁻¹ • pull ρ h y R
def velocity (g : Geometry) (ρ h y : ℝ) (R : Field) : Field :=
  (ρ*√ρ)⁻¹ • pull ρ h y (TubeLap.B g h R)
def action (g : Geometry) (ρ h y : ℝ) (V R : Field) : Field :=
  (ρ^2*√ρ)⁻¹ • pull ρ h y (TubeLap.D g h V R)
def potential (g : Geometry) (ρ h y : ℝ) (V : Field) : Field :=
  (ρ^2)⁻¹ • pull ρ h y (g.tubeField h V)
def wave (P : Wall.Layer.Patch g) (ρ h y S : ℝ) (f : Field) :=
  dilate (windowed P h y S f) ρ⁻¹

def operator (g : Geometry) (ρ h y : ℝ) (V r : Field) : Field :=
  fun p => -dy (dy r) p + drift g ρ h y p * dy r p -
    metric g ρ h y p ^ 2 * dx (dx r) p -
    metric g ρ h y p * dx (metric g ρ h y) p * dx r p +
    metric g ρ h y p ^ 2 * potential g ρ h y V p * r p

lemma operator_smul (g : Geometry) (ρ h y : ℝ) (V r : Field) (a : ℝ) :
    operator g ρ h y V (a • r) = a • operator g ρ h y V r := by
  funext p
  simp only [operator,dx_smul,dy_smul,Pi.smul_apply,smul_eq_mul]
  ring

lemma velocity_eq (hg : g.Admissible) (hr : ContDiff ℝ ∞ R) (ρ h y : ℝ) :
    velocity g ρ h y R = (-2:ℝ) • dy (axis ρ h y R) + drift g ρ h y * axis ρ h y R := by
  funext p
  simp only [velocity,axis,dy_smul,first_y hr,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,
    smul_eq_mul,read,TubeLap.B,drift_eq hg,div_eq_mul_inv,mul_inv]
  ring

lemma operator_pull (hg : g.Admissible) (hr : ContDiff ℝ ∞ r) (ρ h y : ℝ) (V : Field) :
    operator g ρ h y V (pull ρ h y r) = (ρ^2)⁻¹ • pull ρ h y (TubeLap.D g h V r) := by
  funext p
  rw [operator,second_y hr,second_x hr,first_y hr,first_x hr,drift_eq hg,dx_metric hg]
  simp only [Pi.smul_apply,smul_eq_mul,read,TubeLap.D,metric,potential,div_eq_mul_inv,inv_pow]
  rw [show g.tubeField h V (slot ρ h y p) = V (chart g h (slot ρ h y p)) from rfl,
    show (slot ρ h y p).1 = atLine ρ h y p.2 from rfl]
  ring

lemma action_eq (hg : g.Admissible) (hr : ContDiff ℝ ∞ R) (ρ h y : ℝ) (V : Field) :
    action g ρ h y V R = operator g ρ h y V (axis ρ h y R) := by
  rw [axis,operator_smul,operator_pull hg hr,smul_smul,mul_comm (√ρ)⁻¹,← mul_inv]
  rfl

lemma wave_eq (P : Wall.Layer.Patch g) (hp : slot ρ h y p ∈ cover g h) (S : ℝ) (f : Field) :
    wave P ρ h y S f p = S*g.tubeField h f (slot ρ h y p) :=
  window_value P hp _ _

lemma wave_equation (P : Wall.Layer.Patch g) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hp : slot ρ h y p ∈ cover g h) (S : ℝ) (V : Field) :
    operator g ρ h y V (wave P ρ h y S f) p =
      S/ρ^2 * (metric g ρ h y p ^ 2 * TubeLap.op h V f (chart g h (slot ρ h y p))) := by
  have hs := (P.mul_smooth hf).smooth
  have ht : ContDiff ℝ ∞ (g.tubeField h (localized P S f)) :=
    (show ContDiff ℝ ∞ (localized P S f) from hs.const_smul S).comp (chart_smooth P.geo h)
  change operator g ρ h y V (pull ρ h y (g.tubeField h (localized P S f))) p = _
  rw [operator_pull P.geo ht,Pi.smul_apply,smul_eq_mul,read,
    TubeLap.formula P.geo hp (show ContDiff ℝ ∞ (localized P S f) from hs.const_smul S)]
  have he := ModePeak.germ P hp f
  rw [TubeLap.op,localized,lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Wall.local_lap he,he.eq_of_nhds,TubeLap.op,metric,read,div_eq_mul_inv]
  ring

end Tangential.ModeScale
