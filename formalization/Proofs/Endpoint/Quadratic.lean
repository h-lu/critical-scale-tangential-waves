module
public import Proofs.Interface.Scale
public import Mathlib.Analysis.Calculus.LHopital

/-! Quadratic increments at a minimum. Degenerate minima are allowed. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

structure Minimum (J : Line) (m z : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ J
  value : J z = m
  least : ∀ y, m ≤ J y

variable {J : Line} {m z y : ℝ}
def coeff (J : Line) (z : ℝ) := iteratedDeriv 2 J z / 2
def quotient (J : Line) (z y : ℝ) :=
  if y = z then coeff J z else (J y - J z) / (y-z)^2

namespace Minimum
variable (h : Minimum J m z)
include h
lemma zero : deriv J z = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall fun t => h.value.le.trans (h.least t)

lemma quotient_cont : ContinuousAt (quotient J z) z := by
  have hf := h.smooth.differentiable (by simp)
  have hd : Differentiable ℝ (deriv J) := ((h.smooth.of_le
    (show (1:ℕ∞ω)+1 ≤ ∞ by simp)).deriv' (n:=1)).differentiable (by simp)
  have h₁ : ∀ᶠ y in 𝓝[≠] z, HasDerivAt (fun y => J y - J z) (deriv J y) y :=
    Eventually.of_forall fun t => (hf t).hasDerivAt.sub_const _
  have h₂ : ∀ᶠ y in 𝓝[≠] z, HasDerivAt (fun y => (y-z)^2) (2*(y-z)) y := by
    filter_upwards with t
    simpa using! (((hasDerivAt_id' t).sub_const z).pow 2)
  have hn : ∀ᶠ y in 𝓝[≠] z, 2*(y-z) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  have he : Tendsto (fun y => deriv J y / (2*(y-z))) (𝓝[≠] z) (𝓝 (coeff J z)) := by
    have hh := (hd z).hasDerivAt.tendsto_slope.div_const 2
    rw [coeff,iteratedDeriv_succ,iteratedDeriv_one]
    apply hh.congr
    intro t
    rw [slope_def_field,h.zero,sub_zero,div_div,mul_comm _ (2:ℝ)]
  have ha : Tendsto (fun y => J y - J z) (𝓝[≠] z) (𝓝 0) := by
    simpa using ((hf.continuous.tendsto z).mono_left nhdsWithin_le_nhds).sub_const (J z)
  have hb : Tendsto (fun y => (y-z)^2) (𝓝[≠] z) (𝓝 0) := by
    simpa using (((show Tendsto id (𝓝[≠] z) (𝓝 z) from nhdsWithin_le_nhds)).sub_const z).pow 2
  have hl := HasDerivAt.lhopital_zero_nhdsNE h₁ h₂ hn ha hb he
  have hc : ContinuousWithinAt (quotient J z) {z}ᶜ z := by
    rw [ContinuousWithinAt,show quotient J z z = coeff J z by simp [quotient]]
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (show t ≠ z from ht)).symm
  simpa using hc.insert

lemma factor (y : ℝ) : J y - m = quotient J z y * (y-z)^2 := by
  rw [← h.value,quotient]
  split
  · subst y; simp
  next hn => exact (div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn))).symm

lemma nonneg : 0 ≤ coeff J z := by
  have ht : Tendsto (quotient J z) (𝓝[≠] z) (𝓝 (coeff J z)) := by
    simpa only [show quotient J z z = coeff J z by simp [quotient]]
      using h.quotient_cont.continuousWithinAt (s:={z}ᶜ) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quotient,ite_eq_right (show t ≠ z from ht),h.value]
  exact div_nonneg (sub_nonneg.mpr (h.least t)) (sq_nonneg _)

lemma lower (hp : 0 < coeff J z) :
    ∀ᶠ y in 𝓝 z, coeff J z / 2 * (y-z)^2 ≤ J y - m := by
  have he : coeff J z / 2 < quotient J z z := by simp [quotient,half_lt_self hp]
  filter_upwards [h.quotient_cont.eventually (lt_mem_nhds he)] with t ht
  rw [h.factor]
  exact mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)

lemma isolated (hp : 0 < coeff J z) : ∀ᶠ y in 𝓝 z, J y = m → y = z := by
  filter_upwards [h.lower hp] with t ht
  intro he
  by_contra hn
  rw [he,sub_self] at ht
  exact ht.not_gt (mul_pos (half_pos hp) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))

end Minimum
end Tangential.PulseEnd
