module
public import Proofs.PowerAxis.Equation

/-! Control of the scalar profile and its first derivative by one normal slice. -/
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


def Limited (e : Focus g c) (B : ℝ) (n : ℕ) := ∀ (P : Wall.Layer.Patch g) j z,
  |profile e n j z| ≤ B * fiber g e.ρ (e.H n) (PowerFull.rawY P e n (j+1)) z ∧
  |deriv (profile e n j) z| ≤ B * fiber g e.ρ (e.H n) (PowerFull.rawY P e n (j+1)) z

lemma limited (e : Focus g c) : ∃ B > 0, ∀ᶠ n in atTop, Limited e B n := by
  have h := low_test e
  obtain ⟨a,ha,hh⟩ := test_bound h.toTest
  obtain ⟨b,hb,he⟩ := test_bound h.tangent
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [hh,he] with n hn hm P j z
  rw [← project P e n j]
  have hs := PowerFull.smoothY P e n (j+1)
  exact ⟨projected (e.data.setup n).toTube e.pos hs hs.continuous (PowerFull.value _)
    (inside (e.data.setup n) (h.cut n)) ((hn z).weaken (le_add_of_nonneg_right hb.le)),
    derivative_bound (e.data.setup n) e.pos hs (h.smooth n) (h.cut n) (hn z) (hm z)⟩

structure Accuracy (e : Focus g c) (T B C : ℝ) (n : ℕ) : Prop where
  limited : Limited e B n
  coeff : ∀ z ∈ span e.ρ T, |beta e n z| ≤ 1/T ∧ |target e z - alpha e n z| ≤ 1/T
  ordinary : ∀ z ∈ span e.ρ T, Bound volume (slice (high e n) z - slice (low e n) z) (C/T)
  clipped : ∀ {M q}, Guard e.ρ T M q → ∀ z ∈ span e.ρ T,
    Bound volume (slice (high e n) z - slice (PowerSlice.clipped q e.R) z) (C/T)

lemma accuracy (e : Focus g c) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ T > 0, ∀ᶠ n in atTop, Accuracy e T B C n := by
  obtain ⟨B,hB,hl⟩ := limited e
  obtain ⟨D,hD,hd⟩ := moment e.tests.axis.toTest
  have h := e.pos
  have hr := (PowerRank.model e).rapid.smooth
  refine ⟨B,2+8/e.ρ*D,hB,by positivity,fun T hT => ?_⟩
  filter_upwards [hl,close e hT,approx (high_test e) hr e.axis.2.2.1 hT,
    approx (low_test e).toTest hr e.axis.2.2.1 hT] with n hm hc ha hb
  refine ⟨hm,hc,fun z hz => (PowerSlice.distance (ha z hz) (hb z hz)).weaken ?_,
    fun hq z hz => (PowerSlice.distance (ha z hz) (clip_bound e.pos hT hq hr.continuous (hd z))).weaken ?_⟩
  · rw [← add_div,one_add_one_eq_two]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hT.le
  rw [← div_div,div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hT.le

end Tangential.PowerAxis
