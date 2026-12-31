module
public import Proofs.ModeScale.Projection

/-! Eliminating the reflected action in the normalized coordinates. -/
@[expose] public noncomputable section
namespace Tangential.ModeScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact
open Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}

variable {u v : Field} {k l : ℝ} {w : Deformation.Double}
open TubeSource TubeWeak ReflectLift

lemma pairing_integrable (P : Wall.Layer.Patch g) (b : Setup g h R)
    (hr : TubeLap.Profile g h r) (hf : ContDiffOn ℝ ∞ f g.closed) (y : ℝ) :
    Integrable (fun s => Reflection.inner g h (g.tubeField h f) r (y,s)) (ν g h) := by
  have hc : Continuous (g.tubeField h (P.φ*f)) :=
    (P.mul_smooth hf).smooth.continuous.comp (chart_smooth b.geo h).continuous
  have he := fiber_int b.geo (fiber_cont b.toTube hc y) (on_line b hr y)
  apply he.congr
  filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hs
  simp only [Reflection.inner,show g.tubeField h (P.φ*f) (y,s) = g.tubeField h f (y,s)
    from (ModePeak.germ P (p:=(y,s)) hs f).eq_of_nhds]

lemma backward_value (P : Wall.Layer.Patch g) (b : Setup g h R)
    (hr : TubeLap.Profile g h r) (hf : ContDiffOn ℝ ∞ f g.closed) (y : ℝ) :
    backward g h R f r y =
      2 * g.sectionPair h r R y * g.projected h R f y - g.projected h r f y := by
  have h₁ := pairing_integrable P b (TubeLap.base b) hf y
  have h₂ := pairing_integrable P b hr hf y
  unfold backward Geometry.projected
  rw [fiber_eq _ _ _ _ (mirror g h R r),fiber_eq _ _ _ (g.tubeField h f) R,
    fiber_eq _ _ _ (g.tubeField h f) r,← integral_const_mul,
    ← integral_sub (h₁.const_mul _) h₂]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Reflection.inner,mirror_eq]
  ring

lemma scalar_action_axis (b : Setup g h R) (hρ : 0 < ρ) (y t : ℝ) (V : Field) :
    scalar g ρ h y (axis ρ h y R) (action g ρ h y V R) t =
      (ρ^2)⁻¹ * g.sectionPair h (TubeLap.D g h V R) R (atLine ρ h y t) := by
  rw [axis,action,scalar_pull (v:=(ρ^2*√ρ)⁻¹ • pull ρ h y (TubeLap.D g h V R))
    (u:=TubeLap.D g h V R) (l:=(ρ^2*√ρ)⁻¹) b
    (TubeLap.base b) hρ y _ (fun _ _ => rfl)]
  have hp := sqrt_pos.mpr hρ
  have he : ρ * (√ρ)⁻¹ * (ρ^2*√ρ)⁻¹ = (ρ^2)⁻¹ := by
    field_simp
    nlinarith only [sq_sqrt hρ.le]
  rw [he]

def returned (g : Geometry) (ρ h y : ℝ) (R D f : Field) : Line :=
  fun t => 2*scalar g ρ h y R D t * scalar g ρ h y R f t - scalar g ρ h y D f t

lemma returned_value (P : Wall.Layer.Patch g) (b : Setup g h R) (hρ : 0 < ρ)
    (hv : ContDiffOn ℝ ∞ V g.Ω) (hf : ContDiffOn ℝ ∞ f g.closed) (y S t : ℝ) :
    returned g ρ h y (axis ρ h y R) (action g ρ h y V R) (wave P ρ h y S f) t =
      (ρ*√ρ)⁻¹*S * backward g h R f (TubeLap.D g h V R) (atLine ρ h y t) := by
  have hd := (TubeLap.base b).action b hv
  rw [returned,scalar_action_axis b hρ,scalar_axis P b hρ,action,scalar_wave P b hρ hd,
    backward_value P b hd hf]
  have hp := sqrt_pos.mpr hρ
  field_simp
  rw [sq_sqrt hρ.le]
  ring

end Tangential.ModeScale
