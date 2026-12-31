module
public import Proofs.ModeIntegral.Weight

/-! The differentiated metric pairing has the same limiting derivative as the flat pairing. -/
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

include d hb hρ

lemma Test.drift_bound (e : Test ρ H F f) :
    Fall (fun n => F n * ModeScale.drift g ρ (H n) (Y n)) := by
  obtain ⟨δ,D,_,hD,hk⟩ := ModePeak.coefficients d.geo
  obtain ⟨a,M,ha,hM,he⟩ := e.fall
  refine ⟨a,M*(D/ρ),ha,by positivity,?_⟩
  filter_upwards [he,d.small.eventually Wall.Jet.small_one] with n hn hs p
  by_cases hp : ρ⁻¹*p.1 ∈ ReflectLift.band (H n)
  · have hx : slot ρ (H n) (Y n) p ∈ cover g (H n) := ReflectLift.band_in (hb n) hp
    rw [Pi.mul_apply,abs_mul,drift_eq d.geo,div_mul_eq_mul_div,abs_div,abs_of_pos hρ]
    apply (mul_le_mul (hn p) (div_le_div_of_nonneg_right ((hk _ hs).first _ hx) hρ.le)
      (by positivity) (by positivity)).trans_eq
    ring
  rw [Pi.mul_apply,e.cut n p hp,zero_mul,abs_zero]
  positivity

lemma Edge.weight (e : Edge ρ H F f) : Edge ρ H (weighted g ρ H Y F) f := by
  have ht := e.toTest.weight d hb
  refine ⟨ht,⟨fun n => dy_smooth (ht.smooth n),fun n => (ht.cut n).tangent,
    ?_,?_,e.tangent.cont⟩,e.regular⟩
  · let G := fun n => dy (F n) - F n * ModeScale.drift g ρ (H n) (Y n)
    have hc (n : ℕ) : Cut ρ (H n) (G n) := by
      intro p hp
      simp only [G,Pi.sub_apply,Pi.mul_apply,e.tangent.cut n p hp,e.cut n p hp,zero_mul,sub_zero]
    have he : Fall G := e.tangent.fall.sub (e.drift_bound d hρ hb)
    rw [show (fun n => dy (weighted g ρ H Y F n)) = weighted g ρ H Y G from
      funext fun n => (e.cut n).div_derivative (e.smooth n) (hb n) _]
    exact fall_weighted hb hc he
  intro x X hx
  have he := ((e.tangent.limit x X hx).sub
    ((e.limit x X hx).mul (drift_limit d ρ hx))).div (metric_limit d ρ hx) one_ne_zero
  rw [mul_zero,sub_zero,div_one] at he
  exact he.congr fun n => (congrFun ((e.cut n).div_derivative (e.smooth n) (hb n)
    (Y n)) (X n)).symm

end Tangential.ModeIntegral
