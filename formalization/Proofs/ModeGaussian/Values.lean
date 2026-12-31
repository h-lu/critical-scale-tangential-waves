module
public import Proofs.ModeGaussian.Project

/-! The section and the mode acquire the correct respective factors in each coordinate. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

variable (b : Setup g h R) (hρ : 0 < ρ) (hξ : GaussianCutoff ξ)
include b hρ hξ

lemma reading (P : Wall.Layer.Patch g) (c : Cells) (y S : ℝ) (f : Field) (t : ℝ) :
    proj (test g c ξ ρ h y) (wave P ρ h y S f) t =
      ρ*(S/mass) * g.G c ξ h f (atLine ρ h y t) :=
  project hρ hξ b c y (g.tubeField h f) (fun _ hp => wave_eq P (ReflectLift.band_in b hp) S f) t

lemma read_speed (P : Wall.Layer.Patch g) (c : Cells) (y S : ℝ) (f : Field) (t : ℝ) :
    deriv (proj (test g c ξ ρ h y) (wave P ρ h y S f)) t =
      S/mass * (h*deriv (g.G c ξ h f) (atLine ρ h y t)) :=
  deriv_read hρ y t (reading b hρ hξ P c y S f)

lemma amplitude (c : Cells) (y t : ℝ) :
    proj (test g c ξ ρ h y) (axis ρ h y R) t =
      ρ*((√ρ)⁻¹/mass) * g.rGaussian c ξ h R (atLine ρ h y t) :=
  project hρ hξ b c y R (fun _ _ => rfl) t

lemma amp_speed (c : Cells) (y t : ℝ) :
    deriv (proj (test g c ξ ρ h y) (axis ρ h y R)) t =
      (√ρ)⁻¹/mass * (h*deriv (g.rGaussian c ξ h R) (atLine ρ h y t)) :=
  deriv_read hρ y t (amplitude b hρ hξ c y)

omit hξ in
lemma axis_speed (P : Wall.Layer.Patch g) (y S t : ℝ) (f : Field) :
    scalar g ρ h y (dy (axis ρ h y R)) (wave P ρ h y S f) t =
      (√ρ)⁻¹*S * (h*g.projected h (dx R) f (atLine ρ h y t)) := by
  rw [axis,dy_smul,first_y b.input.2.1,smul_smul,scalar_wave P b hρ (TubeLap.base b).x]
  field_simp

end Tangential.ModeGaussian
