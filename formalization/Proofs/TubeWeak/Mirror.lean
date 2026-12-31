module
public import Proofs.TubeWeak.Pair

/-! Reflection on smooth compact normal profiles and tests with periodic scalar factors. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

variable {q : Line} {y : ℝ}

def mirror (g : Geometry) (h : ℝ) (R r : Field) : Field :=
  (2:ℝ) • (liftLine (g.sectionPair h r R) * R) - r

lemma mirror_eq (g : Geometry) (h : ℝ) (R r : Field) (p : Pt) :
    mirror g h R r p = 2 * g.sectionPair h r R p.1 * R p - r p :=
  congrArg (· - r p) (mul_assoc _ _ _).symm

lemma factor_out (g : Geometry) (h y : ℝ) (R r : Field) (q : Line) :
    g.sectionPair h (liftLine q * r) R y = q y * g.sectionPair h r R y := by
  rw [fiber_eq,fiber_eq,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    simp only [Reflection.inner,Pi.mul_apply,liftLine]; ring)

lemma mirror_mul (g : Geometry) (h : ℝ) (R r : Field) (q : Line) :
    mirror g h R (liftLine q * r) = liftLine q * mirror g h R r := by
  funext p
  rw [mirror_eq,factor_out,Pi.mul_apply,Pi.mul_apply,mirror_eq,liftLine]
  ring

variable (b : Setup g h R) (hr : TubeLap.Profile g h r)
include b hr

lemma rep_pair : g.sectionPair h r R = g.projected h R (extend g h r) := by
  funext y
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hs
  rw [Reflection.inner,Reflection.inner,hr.pull b (p:=(y,s)) hs]

lemma moving : TubeLap.Profile g h (mirror g h R r) := by
  have hc : ContDiff ℝ ∞ (g.sectionPair h r R) := by
    rw [rep_pair b hr]
    exact ReflectLift.regular b (n:=⊤) (hr.physical b).1.contDiffOn
  have hp : Function.Periodic (g.sectionPair h r R) g.ell := by
    rw [rep_pair b hr]
    exact b.periodic _
  exact (((TubeLap.base b).times hc hp).smul 2).sub hr

lemma test_pair :
    g.reflectedD h R (jet (extend g h r),jet (extend g h (mirror g h R r))) := by
  have hm := moving b hr
  refine ⟨test_form b.geo.isOpen ⟨_,hr.physical b⟩,test_form b.geo.isOpen ⟨_,hm.physical b⟩,?_,?_⟩
  · filter_upwards [ae_restrict_mem (outside_measurable b.geo)] with x hx
    have hn : x ∉ zone g := not_lt.mpr hx.2
    change extend g h (mirror g h R r) x = -extend g h r x
    rw [off_tube b.toTube hn,off_tube b.toTube hn,neg_zero]
  filter_upwards [ae_restrict_mem cover_open.measurableSet] with p hp
  change g.tubeField h (extend g h (mirror g h R r)) p =
    2 * g.projected h R (extend g h r) p.1 * R p - g.tubeField h (extend g h r) p
  rw [hm.pull b hp,hr.pull b hp,mirror_eq,rep_pair b hr]

lemma separated (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q g.ell) :
    g.reflectedD h R (jet (extend g h (liftLine q * r)),
      jet (extend g h (liftLine q * mirror g h R r))) := by
  rw [← mirror_mul]
  exact test_pair b (hr.times hq hp)

end Tangential.TubeWeak
