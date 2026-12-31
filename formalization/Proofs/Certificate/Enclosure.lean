module
public import Proofs.Certificate.Trace
public import Proofs.Graph.Estimate

/-! Certified replacement of the exact matched upper potential on
the comparison rectangle. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Upper
open Set Real

def slope (x : ℝ) := 9*x + 4*(sine 0 32 rowData (π*x)*π)/D

lemma val_D (x : ℝ) : HasDerivAt val (slope x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_add 1).const_mul (9/2)).add
    ((((line_D 0 32 rowData (π*x)).comp x ((hasDerivAt_id' x).const_mul π)).const_mul 4).div_const
      (D:ℝ))
  convert h using 1
  · rfl
  unfold slope
  push_cast
  ring

lemma slope_D (x : ℝ) : HasDerivAt slope (9-π^2*mat x) x := by
  have h := ((hasDerivAt_id' x).const_mul 9).add
    (((((sine_D 0 32 rowData (π*x)).comp x ((hasDerivAt_id' x).const_mul π)).mul_const π).const_mul
      4).div_const (D:ℝ))
  convert h using 1
  · rfl
  unfold mat
  ring

lemma val_one : val 1 = 9 := by
  unfold val
  rw [mul_one,line_edge,endpoint]
  norm_num

lemma slope_zero : slope 0 = 0 := by simp [slope,sine_zero]
lemma slope_one : slope 1 = 9 := by simp [slope,sine_edge]

theorem approx {V : Line} (h : IsUpper V) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |val x - V (9*x)| ≤ 3/10^8 := by
  let e : Line := fun t => val t - V (9*t)
  let d : Line := fun t => slope t - deriv V (9*t)*9
  let w : Line := fun t => 9-π^2*mat t - deriv (deriv V) (9*t)*9*9
  let u : Line := fun t => val t + V (9*t)
  let δ : Line := fun t => (π^2/81 - (Q:ℝ)/D)*mat t
  have he (t : ℝ) : HasDerivAt e (d t) t := by
    have hf := (h.smooth.differentiable (by simp) (9*t)).hasDerivAt
    exact (val_D t).sub (by simpa only [Function.comp_def,mul_one] using hf.comp t ((hasDerivAt_id' t).const_mul 9))
  have hd (t : ℝ) : HasDerivAt d (w t) t := by
    have hf := ((h.matched.1.deriv' (n:=1)).differentiable (by decide) (9*t)).hasDerivAt
    exact (slope_D t).sub (by simpa only [Function.comp_def,mul_one] using
      (hf.comp t ((hasDerivAt_id' t).const_mul 9)).mul_const 9)
  have hu (t : ℝ) : 4/5 ≤ u t := (lower _).trans (le_add_of_nonneg_right (h.pos _).le)
  have hδ (t : ℝ) : |δ t| ≤ 1/10^16 := by
    unfold δ
    rw [abs_mul]
    exact (mul_le_mul Q_err (mat_bound _) (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hw (t : ℝ) : w t = 81*(u t*e t - R t - δ t) := by
    unfold w u e δ R
    linarith only [h.matched.2.1 (9*t)]
  have h₀ : d 0 = 0 := by
    have hh := h.odd 0
    rw [neg_zero] at hh
    simp only [d,slope_zero,mul_zero]
    linarith
  have h₁ : e 1 * d 1 ≤ 0 := by
    simp only [e,d,slope_one,val_one,mul_one]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_abs_self _).trans (h.above _).le))
      (by linarith only [(abs_le.mp (h.slope_one 9)).2])
  exact uniform he hd hu hδ hw h₀ h₁ hx

end Tangential.Certificate.Upper
