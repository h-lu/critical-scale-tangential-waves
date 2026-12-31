module
public import Proofs.ModeScale.Reflection

/-! The exact normalized equation in a cell window, including the endpoint parameters. -/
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

def forcing (g : Geometry) (ρ h y : ℝ) (R B D f : Field) : Field :=
  fun p => deriv (scalar g ρ h y R f) p.2 * B p + scalar g ρ h y R f p.2 * D p +
    (-deriv (scalar g ρ h y B f) p.2 - returned g ρ h y R D f p.2) * R p

lemma scaling (hρ : 0 < ρ) (B D r v d u e S : ℝ) :
    (√ρ)⁻¹*S*v*((ρ*√ρ)⁻¹*B) + √ρ*S*d*((ρ^2*√ρ)⁻¹*D) +
    (-((ρ*√ρ)⁻¹*S*u)-(ρ*√ρ)⁻¹*S*e)*((√ρ)⁻¹*r) =
      S/ρ^2 * (v*B + d*D + (-u-e)*r) := by
  have hp := sqrt_pos.mpr hρ
  field_simp
  rw [sq_sqrt hρ.le]
  ring

variable (P : Wall.Layer.Patch g) (m : ClassicalMode g h R V η w f) (hρ : 0 < ρ)
include m hρ

lemma scale_rhs (y S : ℝ) (p : Pt) :
    forcing g ρ h y (axis ρ h y R) (velocity g ρ h y R)
      (action g ρ h y V R) (wave P ρ h y S f) p =
        S/ρ^2 * rhs g h R V f (slot ρ h y p) := by
  have b := m.setup
  have hr := TubeLap.base b
  rw [forcing,returned_value P b hρ m.potential m.smooth,scalar_axis P b hρ,
    axis,velocity,action,deriv_scalar P b hρ hr m.smooth,
    deriv_scalar P b hρ (hr.velocity b) m.smooth]
  simp only [Pi.smul_apply,smul_eq_mul,read,rhs,ModeMoment.backward_velocity b,deriv.neg,mul_neg]
  exact scaling hρ _ _ _ _ _ _ _ _

theorem equation (y S : ℝ) (hp : slot ρ h y p ∈ cover g h) :
    operator g ρ h y V (wave P ρ h y S f) p =
      (1-η)*forcing g ρ h y (axis ρ h y R) (velocity g ρ h y R)
        (action g ρ h y V R) (wave P ρ h y S f) p := by
  rw [wave_equation P m.smooth hp,scale_rhs P m hρ,metric,read,m.inner_equation hp,mul_left_comm]

end Tangential.ModeScale
