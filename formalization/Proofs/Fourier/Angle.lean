module
public import Proofs.Counts.Repeated

/-! Real angular modes. Nonnegative indices are cosines and negative
indices are sines, with the signed frequency kept in the argument. -/
@[expose] public noncomputable section
namespace Tangential.Angle
open MeasureTheory Set
open scoped ContDiff

def freq (T : ℝ) (j : ℤ) := tau * j / T
def c (T : ℝ) (j : ℤ) : Line := fun z => Real.cos (freq T j * z)
def s (T : ℝ) (j : ℤ) : Line := fun z => Real.sin (freq T j * z)
def raw (T : ℝ) (j : ℤ) := if 0 ≤ j then c T j else s T j
def scale (T : ℝ) (j : ℤ) := Real.sqrt (if j = 0 then T else T/2)
def q (T : ℝ) (j : ℤ) : Line := fun z => raw T j z / scale T j
variable {T : ℝ} (ht : 0 < T) (i j : ℤ)

lemma c_smooth : ContDiff ℝ ∞ (c T j) := by unfold c; fun_prop
lemma s_smooth : ContDiff ℝ ∞ (s T j) := by unfold s; fun_prop
lemma raw_smooth : ContDiff ℝ ∞ (raw T j) := by
  unfold raw
  split
  · exact c_smooth _
  · exact s_smooth _

lemma c_der (x : ℝ) : HasDerivAt (c T j) (-(s T j x) * freq T j) x := by
  unfold c s
  simpa using ((hasDerivAt_id' x).const_mul (freq T j)).cos
lemma s_der (x : ℝ) : HasDerivAt (s T j) (c T j x * freq T j) x := by
  unfold c s
  simpa using ((hasDerivAt_id' x).const_mul (freq T j)).sin

lemma raw_dd (x : ℝ) : deriv (deriv (raw T j)) x = -(freq T j)^2 * raw T j x := by
  unfold raw
  split
  · rw [show deriv (c T j) = fun z => -(s T j z) * freq T j from
      funext fun z => (c_der j z).deriv, show deriv (fun z => -s T j z * freq T j) x = -(c T j x * freq T j) * freq T j from ((s_der j x).neg.mul_const _).deriv]
    ring
  · rw [show deriv (s T j) = fun z => c T j z * freq T j from
      funext fun z => (s_der j z).deriv, ((c_der j x).mul_const _).deriv]
    ring

lemma dd (x : ℝ) : deriv (deriv (q T j)) x = -(freq T j)^2 * q T j x := by
  have h : Differentiable ℝ (raw T j) := (raw_smooth _).differentiable (by simp)
  unfold q
  rw [show deriv (fun z => raw T j z / scale T j) = fun z => deriv (raw T j) z / scale T j
    from funext fun z => ((h z).hasDerivAt.div_const _).deriv,deriv_div_const, raw_dd]
  ring

include ht
lemma freq_mul : freq T j * T = j * (2 * Real.pi) := by
  rw [freq,div_mul_cancel₀ _ ht.ne',mul_comm,tau]

lemma c_period : Function.Periodic (c T j) T := fun x => by
  unfold c
  rw [mul_add,freq_mul ht,Real.cos_add_int_mul_two_pi]
lemma s_period : Function.Periodic (s T j) T := fun x => by
  unfold s
  rw [mul_add,freq_mul ht,Real.sin_add_int_mul_two_pi]

lemma test : testZ (some T) (q T j) := by
  have h : Function.Periodic (raw T j) T := by
    unfold raw
    split
    · exact c_period ht _
    · exact s_period ht _
  exact ⟨(raw_smooth j).div_const _,fun x => congrArg (· / scale T j) (h x)⟩

lemma positive : 0 < scale T j := by unfold scale; split <;> positivity

lemma mean_c : (∫ x in Ioo 0 T, c T j x) = if j = 0 then T else 0 := by
  split
  next h => simp [h,c,freq,Real.volume_real_Ioo,ht.le]
  next h =>
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun x _ => s_der j (T := T) x)
      (((c_smooth j).continuous.mul continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le ht.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      integral_mul_const,show s T j T = s T j 0 from by simpa using s_period ht j 0,
      sub_self] at hd
    exact (mul_eq_zero.mp hd).resolve_right
      (div_ne_zero (mul_ne_zero tau_pos.ne' (by exact_mod_cast h)) ht.ne')

lemma mean_s : (∫ x in Ioo 0 T, s T j x) = 0 := by
  by_cases h : j = 0
  · simp [h,s,freq]
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun x _ => c_der j (T := T) x)
    (((s_smooth j).continuous.neg.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_mul_const,integral_neg,show c T j T = c T j 0 from by simpa using c_period ht j 0,
    sub_self] at hd
  exact neg_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
    (div_ne_zero (mul_ne_zero tau_pos.ne' (by exact_mod_cast h)) ht.ne'))

end Tangential.Angle

