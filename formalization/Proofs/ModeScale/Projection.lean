module
public import Proofs.ModeScale.Operator

/-! Exact cell normalization of the moving section pairing and its tangential derivative. -/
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

def scalar (g : Geometry) (ρ h y : ℝ) (r v : Field) := Deformation.proj (r / metric g ρ h y) v

lemma full_line (b : Setup g h R) (hr : TubeLap.Profile g h r) (u : Field) (y : ℝ) :
    g.sectionPair h u r y = ∫ s : ℝ, Reflection.inner g h u r (y,s) := by
  rw [truncate b hr]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
    rw [Reflection.inner,hr.zero (y,s) hs,mul_zero,zero_div]

lemma scalar_pull (b : Setup g h R) (hr : TubeLap.Profile g h r)
    (hρ : 0 < ρ) (y k : ℝ)
    (he : ∀ p : Pt, slot ρ h y p ∈ cover g h → v p = l*u (slot ρ h y p)) (t : ℝ) :
    scalar g ρ h y (k • pull ρ h y r) v t =
      ρ*k*l * g.sectionPair h u r (atLine ρ h y t) := by
  let F := fun s => Reflection.inner g h u r (atLine ρ h y t,s)
  have hi := Measure.integral_comp_inv_smul volume F ρ
  simp only [Module.finrank_self,pow_one,abs_of_pos hρ,smul_eq_mul] at hi
  rw [scalar,Deformation.proj,full_line b hr,
    show ρ*k*l * (∫ s, F s) = k*l * ∫ s, F (ρ⁻¹*s) by rw [hi]; ring,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have ha : slot ρ h y (s,t) = (atLine ρ h y t,ρ⁻¹*s) := rfl
  simp only [F,Reflection.inner,Pi.div_apply,Pi.smul_apply,smul_eq_mul,metric,read,ha]
  by_cases hs : ρ⁻¹*s ∈ band h
  · rw [he (s,t) (by rw [ha]; exact band_in b hs),ha]
    ring
  rw [hr.zero (atLine ρ h y t,ρ⁻¹*s) hs]
  ring

variable (P : Wall.Layer.Patch g) (b : Setup g h R) (hρ : 0 < ρ)
include b hρ

lemma scalar_wave (hr : TubeLap.Profile g h r) (y k S : ℝ) (f : Field) (t : ℝ) :
    scalar g ρ h y (k • pull ρ h y r) (wave P ρ h y S f) t =
      ρ*k*S * g.projected h r f (atLine ρ h y t) :=
  scalar_pull b hr hρ y k (fun _ hp => wave_eq P hp S f) t

lemma deriv_scalar (hr : TubeLap.Profile g h r) (hf : ContDiffOn ℝ ∞ f g.closed)
    (y k S t : ℝ) :
    deriv (scalar g ρ h y (k • pull ρ h y r) (wave P ρ h y S f)) t =
      k*S*(h * deriv (g.projected h r f) (atLine ρ h y t)) := by
  have hs := (projected_smooth b hr (hf.mono subset_closure)).differentiable (by simp)
  have he := (((hs _).hasDerivAt.comp t (atLine_deriv ρ h y t)).const_mul (ρ*k*S))
  rw [funext (scalar_wave P b hρ hr y k S f)]
  exact he.deriv.trans (by field_simp)

lemma scalar_axis (y S t : ℝ) (f : Field) :
    scalar g ρ h y (axis ρ h y R) (wave P ρ h y S f) t =
      √ρ*S * g.projected h R f (atLine ρ h y t) := by
  rw [axis,scalar_wave P b hρ (TubeLap.base b)]
  have hp := sqrt_pos.mpr hρ
  have he : ρ*(√ρ)⁻¹ = √ρ := by
    rw [← div_eq_mul_inv,div_eq_iff hp.ne',← sq,sq_sqrt hρ.le]
  rw [he]

end Tangential.ModeScale
