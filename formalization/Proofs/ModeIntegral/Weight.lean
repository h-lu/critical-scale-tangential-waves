module
public import Proofs.ModeIntegral.Continuous

/-! The reciprocal metric on compactly supported tests. No division away from the tube enters the estimates. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

variable {R₀ : Solutions} (d : TubeLimit.Center g H Y y) (hρ : 0 < ρ)
    (hb : ∀ n, Reflection.Setup g (H n) (R₀ n))

def weighted (g : Geometry) (ρ : ℝ) (H Y : Steps) (F : Solutions) : Solutions :=
  fun n => F n / metric g ρ (H n) (Y n)

lemma Cut.div (h : Cut ρ a r) (f : Field) : Cut ρ a (r/f) := by
  intro p hp
  rw [Pi.div_apply,h p hp,zero_div]

lemma Cut.smooth_div (e : Cut ρ h r) (hr : ContDiff ℝ ∞ r)
    (u : Reflection.Setup g h R) (y : ℝ) :
    ContDiff ℝ ∞ (r / metric g ρ h y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : ρ⁻¹*p.1 ∈ ReflectLift.band h
  · have he : slot ρ h y p ∈ cover g h := ReflectLift.band_in u hp
    exact hr.contDiffAt.div (metric_smooth u.geo ρ h y).contDiffAt (factor_pos u.geo he).ne'
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ((e.div _).near hp)

lemma Cut.div_derivative (e : Cut ρ h r) (hr : ContDiff ℝ ∞ r)
    (u : Reflection.Setup g h R) (y : ℝ) :
    dy (r / metric g ρ h y) = (dy r - r * ModeScale.drift g ρ h y) / metric g ρ h y := by
  funext p
  by_cases hp : ρ⁻¹*p.1 ∈ ReflectLift.band h
  · have he : slot ρ h y p ∈ cover g h := ReflectLift.band_in u hp
    have ha : metric g ρ h y p ≠ 0 := (factor_pos u.geo he).ne'
    have hd := (slice_y (hr.differentiable (by simp)) p).div
      (slice_y ((metric_smooth u.geo ρ h y).differentiable (by simp)) p) ha
    rw [dy,Pi.div_apply,Pi.sub_apply,Pi.mul_apply,ModeScale.drift]
    erw [hd.deriv]
    field_simp
  rw [(e.div _).tangent p hp,Pi.div_apply,Pi.sub_apply,Pi.mul_apply,e.tangent p hp,e p hp]
  ring

include hb in
lemma fall_weighted (hc : ∀ n, Cut ρ (H n) (F n)) (he : Fall F) :
    Fall (weighted g ρ H Y F) := by
  obtain ⟨a,M,ha,hM,hm⟩ := he
  obtain ⟨r,hr,hl⟩ := factor_lower (hb 0).geo
  refine ⟨a,M/r,ha,div_pos hM hr,?_⟩
  filter_upwards [hm] with n hn p
  by_cases hp : ρ⁻¹*p.1 ∈ ReflectLift.band (H n)
  · have hx : slot ρ (H n) (Y n) p ∈ cover g (H n) := ReflectLift.band_in (hb n) hp
    have ht : r ≤ metric g ρ (H n) (Y n) p := hl _ _ hx
    rw [weighted,Pi.div_apply,abs_div,abs_of_pos (hr.trans_le ht),div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (hn p) hr ht
  rw [weighted,(hc n).div _ p hp,abs_zero]
  positivity

include hb d in
lemma Test.weight (e : Test ρ H F f) : Test ρ H (weighted g ρ H Y F) f := by
  refine ⟨fun n => (e.cut n).smooth_div (e.smooth n) (hb n) _,fun n => (e.cut n).div _,
    fall_weighted hb e.cut e.fall,fun x X hx => ?_,e.cont⟩
  simpa only [div_one] using! (e.limit x X hx).div (metric_limit d ρ hx) one_ne_zero

end Tangential.ModeIntegral
