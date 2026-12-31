module
public import Proofs.TrialBound.Slopes

/-! Strict range and derivative estimates for the frequency polynomial, including both endpoints. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart
variable {t u : ℝ}

lemma scalar : Trials.ScalarPolynomial 6 chart.freq := by
  obtain ⟨w,hw⟩ := affine_series 6 10 (-1) (fun i => (chart.L i:ℝ)/D)
  refine ⟨w,fun t => ?_⟩
  rw [Chart.Data.freq,poly,show r t = t*10+(-1) by unfold r; ring,Finset.sum_div]
  simpa only [smul_eq_mul,mul_div_assoc] using hw t

lemma freq_diff : Differentiable ℝ chart.freq := by
  unfold Chart.Data.freq poly r
  fun_prop

set_option maxHeartbeats 500000 in
lemma centered (ht : t ∈ seg) (hu : u ∈ seg) :
    |(chart.freq t + 3/5*t) - (chart.freq u + 3/5*u)| ≤ 1/20 * |t-u| := by
  wlog htu : t ≤ u generalizing t u
  · rw [abs_sub_comm,abs_sub_comm t]
    exact this hu ht (le_of_not_ge htu)
  have hh (i : ℕ) := abs_le.mp (pow_lip ht hu i)
  rw [freq_eq,freq_eq,abs_le,abs_of_nonpos (sub_nonpos.mpr htu)]
  have h₁ : r t-r u = 10*(t-u) := by unfold r; ring
  have h₂ := hh 2
  have h₃ := hh 3
  have h₄ := hh 4
  have h₅ := hh 5
  have h₆ := hh 6
  norm_num [abs_of_nonpos (sub_nonpos.mpr htu)] at h₂ h₃ h₄ h₅ h₆
  constructor <;> linarith only [htu,h₁,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

lemma strict_slope (ht : t ∈ seg) : deriv chart.freq t ∈ Ioo (-1) (-0.5) := by
  have hh := speed (g:=fun u => chart.freq u + 3/5*u) ht (by norm_num : (0:ℝ) ≤ 1/20)
    (fun _ hu => centered hu ht)
  have h := (freq_diff t).hasDerivAt.add ((hasDerivAt_id' t).const_mul (3/5))
  change |deriv (chart.freq + fun u => 3/5*u) t| ≤ _ at hh
  rw [h.deriv,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

lemma strict_range (ht : t ∈ seg) :
    chart.freq t ∈ Ioo 2.62 2.75 ∧ |chart.freq t-chart.freq 0| < 0.13 := by
  have hl := (freq_slope ht (show 1/5 ∈ seg from ⟨by norm_num,le_rfl⟩) ht.2).1
  have hr := (freq_slope start ht ht.1).1
  have ha : chart.freq 0 < 2.745 := by rw [freq_eq]; norm_num [r]
  have hb : 2.62 < chart.freq (1/5) := by rw [freq_eq]; norm_num [r]
  rw [abs_lt]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ht.1,ht.2,hl,hr,ha,hb]

lemma frequency : 2.73 < chart.freq 0 ∧ 2.6249 < chart.freq 0.193 ∧ chart.freq 0.195 < 2.6239 := by
  rw [freq_eq,freq_eq,freq_eq]
  norm_num [r]

end Tangential.Certificate.TrialBound
