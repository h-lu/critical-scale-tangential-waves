module
public import Proofs.ModeScale.Coordinates

/-! The metric in the normalized cell and its logarithmic tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.ModeScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact
open Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}

def metric (g : Geometry) (ρ h y : ℝ) := pull ρ h y (TubeMeasure.factor g h)
def drift (g : Geometry) (ρ h y : ℝ) : Field :=
  fun p => dy (metric g ρ h y) p / metric g ρ h y p

lemma metric_smooth (hg : g.Admissible) (ρ h y : ℝ) : ContDiff ℝ ∞ (metric g ρ h y) :=
  smooth_pull (factor_smooth hg h) _ _ _

lemma dx_metric (hg : g.Admissible) (ρ h y : ℝ) (p : Pt) :
    dx (metric g ρ h y) p = h/ρ * g.curvature (atLine ρ h y p.2) := by
  rw [metric,first_x (factor_smooth hg h),Pi.smul_apply,smul_eq_mul,read]
  have he (q : Pt) : dy (TubeMeasure.factor g h) q = g.curvature q.1*h := by
    simp [dy,TubeMeasure.factor]
  rw [he,show (slot ρ h y p).1 = atLine ρ h y p.2 from rfl,div_eq_mul_inv]
  ring

lemma drift_eq (hg : g.Admissible) (ρ h y : ℝ) (p : Pt) :
    drift g ρ h y p = h/ρ * TubeLap.drift g h (slot ρ h y p) := by
  rw [drift,metric,first_y (factor_smooth hg h),Pi.smul_apply,smul_eq_mul,read,read,
    TubeLap.drift,mul_div_assoc]

lemma dx_factor (hg : g.Admissible) (h : ℝ) :
    dx (TubeMeasure.factor g h) = h • dx (TubeMeasure.factor g 1) := by
  funext p
  rw [ModePeak.dx_factor hg,Pi.smul_apply,smul_eq_mul,ModePeak.dx_factor hg]; ring

lemma dy_drift (hg : g.Admissible) (hp : slot ρ h y p ∈ cover g h) :
    dy (drift g ρ h y) p = (dy (dy (metric g ρ h y)) p * metric g ρ h y p -
      dy (metric g ρ h y) p * dy (metric g ρ h y) p) / (metric g ρ h y p)^2 := by
  have hs := metric_smooth hg ρ h y
  exact ((slice_y ((dy_smooth hs).differentiable (by simp)) p).div
    (slice_y (hs.differentiable (by simp)) p)
    (show metric g ρ h y p ≠ 0 from (factor_pos hg hp).ne')).deriv

variable (d : TubeLimit.Center g H Y y)
include d

lemma metric_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => metric g ρ (H n) (Y n) (X n)) atTop (𝓝 1) :=
  ModeWindow.factor_limit d (contract_limit ρ hx)

lemma normal_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => dx (metric g ρ (H n) (Y n)) (X n)) atTop (𝓝 0) := by
  simp only [dx_metric d.geo]
  simpa using! (d.zero.div_const ρ).mul
    ((d.geo.frame.curvature_cont.tendsto _).comp (line_limit d ρ hx.snd_nhds))

lemma tangent_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => dy (metric g ρ (H n) (Y n)) (X n)) atTop (𝓝 0) := by
  simp only [metric,first_y (factor_smooth d.geo _),Pi.smul_apply,smul_eq_mul,read]
  have he (n : ℕ) := dx_factor d.geo (H n)
  simp only [he,Pi.smul_apply,smul_eq_mul]
  have ht := ((dx_smooth (factor_smooth d.geo 1)).continuous.tendsto _).comp (slot_limit d ρ hx)
  simpa using! (d.zero.div_const ρ).mul (d.zero.mul ht)

lemma twice_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => dy (dy (metric g ρ (H n) (Y n))) (X n)) atTop (𝓝 0) := by
  simp only [metric,second_y (factor_smooth d.geo _),Pi.smul_apply,smul_eq_mul,read]
  have he (n : ℕ) : dx (dx (TubeMeasure.factor g (H n))) =
      H n • dx (dx (TubeMeasure.factor g 1)) := by
    rw [dx_factor d.geo (H n),dx_smul]
  simp only [he,Pi.smul_apply,smul_eq_mul]
  have ht := ((dx_smooth (dx_smooth (factor_smooth d.geo 1))).continuous.tendsto _).comp
    (slot_limit d ρ hx)
  simpa using! ((d.zero.div_const ρ).pow 2).mul (d.zero.mul ht)

lemma drift_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => drift g ρ (H n) (Y n) (X n)) atTop (𝓝 0) := by
  simpa using! (tangent_limit d ρ hx).div (metric_limit d ρ hx) one_ne_zero

lemma drift_deriv_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => dy (drift g ρ (H n) (Y n)) (X n)) atTop (𝓝 0) := by
  have ha := metric_limit d ρ hx
  have ht := tangent_limit d ρ hx
  have hh := (((twice_limit d ρ hx).mul ha).sub (ht.mul ht)).div (ha.pow 2) (by norm_num)
  simp only [zero_mul,sub_zero,zero_div] at hh
  exact hh.congr' ((slot_mem d ρ hx).mono fun n hn => (dy_drift d.geo hn).symm)

end Tangential.ModeScale
