module
public import Proofs.PowerSlice.Pair

/-! The two normal weights used by the scalar sequence in the scaled coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PowerAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}

variable {e : Focus g c}


def frame (e : Focus g c) := ModeAxis.axes e.ρ e.H e.L e.F
def low (e : Focus g c) := weighted g e.ρ e.H e.L (frame e)
def high (e : Focus g c) (n : ℕ) := PowerFull.met e n * frame e n
def speed (e : Focus g c) := weighted g e.ρ e.H e.L (ModeAxis.speeds g e.ρ e.H e.L e.F)
def acting (e : Focus g c) := weighted g e.ρ e.H e.L
  (ModeAxis.actions g e.ρ e.H e.L (ModeAxis.fields g e.H e.U 0) e.F)

lemma low_test (e : Focus g c) : Edge e.ρ e.H (low e) e.R :=
  (e.tests.weighted e.center e.pos e.data.setup).axis

lemma speed_test (e : Focus g c) : Edge e.ρ e.H (speed e) ((-2:ℝ) • dy e.R) :=
  (e.tests.weighted e.center e.pos e.data.setup).velocity

lemma acting_test (e : Focus g c) :
    Test e.ρ e.H (acting e) (MovingTest.op (Deformation.potential c e.W) e.R) :=
  (e.tests.weighted e.center e.pos e.data.setup).action

lemma high_test (e : Focus g c) : Test e.ρ e.H (high e) e.R := by
  have ha := e.tests.axis
  refine ⟨fun n => (ModeScale.metric_smooth e.data.geo _ _ _).mul (ha.smooth n),
    fun n => (ha.cut n).mul _,?_,fun x X hx => ?_,ha.cont⟩
  · obtain ⟨a,M,ha',hM,he⟩ := ha.fall
    refine ⟨a,2*M,ha',by positivity,?_⟩
    filter_upwards [he] with n hn p
    by_cases hp : e.ρ⁻¹*p.1 ∈ ReflectLift.band (e.H n)
    · have hs : ModeScale.slot e.ρ (e.H n) (e.L n) p ∈ cover g (e.H n) :=
        ReflectLift.band_in (e.data.setup n) hp
      rw [high,Pi.mul_apply,abs_mul,mul_assoc]
      exact mul_le_mul (factor_abs e.data.geo hs) (hn p) (abs_nonneg _) (by norm_num)
    rw [high,frame,((ha.cut n).mul _ p hp),abs_zero]
    positivity
  · simpa only [one_mul] using! (ModeScale.metric_limit e.center e.ρ hx).mul (ha.limit x X hx)

lemma high_eq (e : Focus g c) (n : ℕ) :
    high e n = ((√e.ρ)⁻¹ • ModeScale.pull e.ρ (e.H n) (e.L n)
      (LevelPure.weight g (e.H n) (e.F n))) / PowerFull.met e n := by
  funext p
  change PowerFull.met e n p * ((√e.ρ)⁻¹ * e.F n (ModeScale.slot e.ρ (e.H n) (e.L n) p)) =
    ((√e.ρ)⁻¹ * (PowerFull.met e n p ^ 2 * e.F n (ModeScale.slot e.ρ (e.H n) (e.L n) p))) /
      PowerFull.met e n p
  by_cases hm : PowerFull.met e n p = 0
  · simp [hm]
  field_simp

end Tangential.PowerAxis
