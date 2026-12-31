module
public import Proofs.LiftGap.Expand

/-! Bounded primitives and the cost of returning them to zero outside a large interval. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {p g : Line}

lemma primitive (hg : compactLine g) :
    ∃ p : Line, ContDiff ℝ ∞ p ∧ deriv p = g ∧ ∃ C > 0, ∀ z, |p z| ≤ C := by
  let p : Line := fun z => ∫ s in (0:ℝ)..z, g s
  have hd (z) : HasDerivAt p (g z) z :=
    intervalIntegral.integral_hasDerivAt_right (hg.1.continuous.intervalIntegrable _ _)
      (hg.1.continuous.stronglyMeasurableAtFilter _ _) hg.1.continuous.continuousAt
  have he : deriv p = g := funext fun z => (hd z).deriv
  have hi := hg.1.continuous.integrable_of_hasCompactSupport hg.2 (μ:=volume)
  refine ⟨p,?_,he,(∫ s, |g s|)+1,add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ => abs_nonneg _) one_pos,fun z => ?_⟩
  · have hs : ContDiff ℝ (∞+1) p := contDiff_succ_iff_deriv.mpr
      ⟨fun z => (hd z).differentiableAt,by simp,he.symm ▸ hg.1⟩
    simpa using hs
  have hn := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f:=g) (μ:=volume) (a:=0) (b:=z)
  simp only [Real.norm_eq_abs] at hn
  exact hn.trans ((setIntegral_le_integral hi.abs
    (Eventually.of_forall fun _ => abs_nonneg _)).trans (lt_add_one _).le)

lemma cutoff_same (hg : HasCompactSupport g) :
    ∀ᶠ n in atTop, ∀ z, cutoff n z * g z = g z := by
  obtain ⟨B,hB⟩ := hg.isCompact.exists_bound_of_continuousOn continuous_id'.continuousOn
  filter_upwards [(show Tendsto (fun n => rate n * B) atTop (𝓝 0) from by
    simpa using rate_lim.mul_const B).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with n hn z
  by_cases hz : z ∈ tsupport g
  · have ha : |rate n*z| < 1/4 := by
      rw [abs_mul,abs_of_pos (rate_pos n)]
      exact (mul_le_mul_of_nonneg_left (by simpa using hB z hz : |z| ≤ B) (rate_pos n).le).trans_lt hn
    obtain ⟨hl,hr⟩ := abs_lt.mp ha
    rw [cutoff,patch,ramp_left one_pos hr.le,ramp_right one_pos (by linarith),sub_zero,one_mul]
  rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

lemma cutoff_cost (n : ℕ) : (∫ s, deriv (cutoff n) s ^ 2) =
    rate n * ∫ s, deriv (patch 1) s ^ 2 := by
  have h := Measure.integral_comp_mul_left (fun s => deriv (patch 1) s ^ 2) (rate n)
  simp only [abs_of_pos (inv_pos.mpr (rate_pos n)),smul_eq_mul] at h
  simp only [cutoff_deriv,mul_pow,integral_mul_const,h]
  field_simp [(rate_pos n).ne']

lemma cutoff_cost_zero : Tendsto (fun n => ∫ s, deriv (cutoff n) s ^ 2) atTop (𝓝 0) := by
  simp only [cutoff_cost]
  simpa using rate_lim.mul_const (∫ s, deriv (patch 1) s ^ 2)

lemma line_sq_int (hg : Continuous g) (hh : HasCompactSupport g) :
    Integrable (fun t => g t ^ 2) :=
  (hg.memLp_of_hasCompactSupport (p:=2) hh).integrable_sq

end Tangential.LiftGap

