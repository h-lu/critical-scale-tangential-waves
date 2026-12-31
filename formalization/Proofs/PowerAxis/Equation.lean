module
public import Proofs.PowerAxis.Profile

/-! The exact rescaled scalar equation and convergence of both scalar coefficients. -/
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


lemma equation (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) (z : ℝ) :
    -(e.ρ^2)*deriv (deriv (profile e n j)) z + beta e n z * deriv (profile e n j) z +
      profile e n j z * alpha e n z = e.d * proj (high e n) (PowerFull.rawY P e n j) z := by
  rw [first,second,profile,alpha_eq,beta_eq,source_eq,← (mul_assoc e.d)]
  have hh := (e.data.chain n).pure j (ModeScale.atLine e.ρ (e.H n) (e.L n) z)
  have hp := e.pos
  rw [mul_right_comm e.d,hh.symm]
  field_simp

def target (e : Focus g c) : Line := fun z =>
  e.ρ^2*PowerForm.coeff (Deformation.potential c e.W) e.R z + (e.C+1)

lemma target_cont (e : Focus g c) : Continuous (target e) := by
  have b := PowerRank.model e
  exact (continuous_const.mul ((b.rapid.operator b.moderate).projected
    b.rapid).continuous).add continuous_const

lemma beta_limit (e : Focus g c) {Z : Steps} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => beta e n (Z n)) atTop (𝓝 0) := by
  have he := ((speed_test e).read e.tests.axis.bg hz).const_mul (e.ρ^2)
  have h : proj ((-2:ℝ) • dy e.R) e.R z = -2 * proj (dy e.R) e.R z := by
    simp only [proj,Pi.smul_apply,smul_eq_mul,← integral_const_mul,mul_left_comm]
  rw [h,MovingTest.proj_normal (PowerRank.model e).rapid e.axis.2.2.1,mul_zero,mul_zero] at he
  exact he

lemma alpha_limit (e : Focus g c) {Z : Steps} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => alpha e n (Z n)) atTop (𝓝 (target e z)) := by
  have ha := ((acting_test e).read e.tests.axis.bg hz).const_mul (e.ρ^2)
  have hb := ((high_test e).read e.tests.axis.bg hz).const_mul (e.C+1)
  rw [e.axis.2.2.1,mul_one] at hb
  exact ha.add hb

lemma close (e : Focus g c) (hT : 0 < T) :
    ∀ᶠ n in atTop, ∀ z ∈ span e.ρ T,
      |beta e n z| ≤ 1/T ∧ |target e z - alpha e n z| ≤ 1/T := by
  refine PowerFull.uniform isCompact_Icc fun z Z hz => ?_
  have hh := (((target_cont e).tendsto z).comp hz).sub (alpha_limit e hz)
  rw [sub_self] at hh
  exact (PowerFull.small (beta_limit e hz) hT).and (PowerFull.small hh hT)

end Tangential.PowerAxis
