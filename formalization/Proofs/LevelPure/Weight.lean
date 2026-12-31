module
public import Proofs.LevelPure.Closed

/-! The scalar moment for physical mass and the other normal moments of a symmetric field. -/
@[expose] public noncomputable section
namespace Tangential.LevelPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d : ℝ} {R u f V r : Field} {v : Jet}
  {x y : graph g.Ω} {q : Line}
variable (b : Setup g h R)

def weight (g : Geometry) (h : ℝ) (R : Field) (p : Pt) := factor g h p ^ 2 * R p

include b

lemma profile : TubeLap.Profile g h (weight g h R) := by
  have hr := TubeLap.base b
  refine ⟨⟨fun s y => ?_,fun p hp => ?_⟩,((factor_smooth b.geo h).pow 2).mul hr.smooth⟩
  · simp only [weight,hr.periodic s y,factor_period b.geo]
  · rw [weight,hr.zero _ hp,mul_zero]

lemma weighted_lift (hq : Scalar g.ell q) :
    lift g h R q = TubeSource.push g h (liftLine q * weight g h R) := by
  funext x
  by_cases hz : x ∈ zone g
  · obtain ⟨p,hp,rfl⟩ := coordinates b.toTube hz
    rw [TubeSource.push_eq b (hq.test (profile b)) hp,lift,
      on_tube b.toTube (hq.test (TubeLap.base b)).toTab hp,Pi.mul_apply,Pi.mul_apply,weight]
    field_simp [(factor_pos b.geo hp).ne']
  rw [lift,TubeSource.push,off_tube b.toTube hz,off_tube b.toTube hz]

lemma pairing (hq : Scalar g.ell q) (hf : L g.Ω f) :
    (∫ x in g.Ω, f x * lift g h R q x) =
      h * ∫ y in TubeWeak.H g, q y * g.projected h (weight g h R) f y := by
  rw [weighted_lift b hq,TubeSource.pairing b (hq.test (profile b)) hf]
  apply congrArg (h * ·)
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change g.sectionPair h _ (liftLine q * weight g h R) y = _
    rw [TubeWeak.coeff_swap g h y (liftLine q * weight g h R),TubeWeak.factor_out,
      TubeWeak.coeff_swap g h y _ (weight g h R)]
    rfl

lemma coeff (hr : TubeLap.Profile g h r) :
    ContDiff ℝ ∞ (g.sectionPair h R r) := by
  rw [show g.sectionPair h R r = g.sectionPair h r R from
    funext fun y => TubeWeak.coeff_swap g h y r R,TubeWeak.rep_pair b hr]
  exact TubeSource.projected_smooth b (TubeLap.base b) (hr.physical b).1.contDiffOn

lemma all_moments (hv : Pure g h R v) (r : Field) :
    g.projected h r v.1 =ᵐ[volume] g.projected h R v.1 * g.sectionPair h R r := by
  filter_upwards [all_reflect b hv] with y hy
  change g.sectionPair h (g.tubeField h v.1) r y = g.projected h R v.1 y * g.sectionPair h R r y
  rw [fiber_eq,fiber_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with s hs
  change g.tubeField h v.1 (y,s) =
    2*g.projected h R v.1 y*R (y,s) - g.tubeField h v.1 (y,s) at hs
  have he : g.tubeField h v.1 (y,s) = g.projected h R v.1 y*R (y,s) := by linarith only [hs]
  rw [Reflection.inner,Reflection.inner,he]
  ring

end Tangential.LevelPure
