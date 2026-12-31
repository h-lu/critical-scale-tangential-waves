module
public import Proofs.Crest.Average

/-! The nonnegative dilation pairing and the bounded boundary terms. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma T_diff : Differentiable ℝ (dilation f) := fun s => (h.dil_deriv s).differentiableAt

lemma T_d2 : Differentiable ℝ (deriv (dilation f)) := by
  rw [show deriv (dilation f) = fun t => 7/4*deriv f t + t*deriv (deriv f) t from
      funext fun t => (h.dil_deriv t).deriv]
  exact fun t => (((deriv2 h.fc t).const_mul (7/4)).fun_add
    ((hasDerivAt_id' t).fun_mul (h.third t))).differentiableAt

lemma T_zero : deriv (dilation f) 0 = 0 := by
  rw [(h.dil_deriv _).deriv,(h.fc.derivative 0).deriv]
  ring

lemma T_bound : ∃ M, ∀ s, |dilation f s| ≤ M := by
  obtain ⟨B,hB⟩ := bd (f:=fun s => 3*f s/4+s*deriv f s)
    (((h.fd.scale 3).div 4).add (h.dd.mul_left NormalBound.fst))
  exact ⟨B+|1/4|,fun s => (abs_sub _ _).trans (add_le_add (hB s) le_rfl)⟩

lemma T_slope : ∃ M, ∀ s, |deriv (dilation f) s| ≤ M := by
  rw [show deriv (dilation f) = fun t => 7/4*deriv f t + t*deriv (deriv f) t from
      funext fun t => (h.dil_deriv t).deriv]
  exact bd ((h.dd.scale (7/4)).add (h.second_decay.mul_left NormalBound.fst))

lemma T_int : Integrable (fun s => k s * dilation f s) := by
  obtain ⟨M,hM⟩ := h.T_bound
  have hp : NormalBound (liftLine (dilation f)) :=
    NormalBound.bounded (h.T_diff.continuous.comp continuous_fst) (B:=M) fun p => hM p.1
  exact (h.kd.mul hp).slice 0

lemma boundary_cont (r : ℝ) : Continuous (deriv (boundary f k r)) := by
  rw [funext fun s => (h.boundary_deriv r s).deriv]
  have hf := h.fc.smooth.continuous
  have hk := h.kc.smooth.continuous
  have hf' := h.fc.smooth.continuous_deriv (by simp)
  have hk' := h.kc.smooth.continuous_deriv (by simp)
  have hf'' : Continuous (deriv (deriv f)) := continuous_iff_continuousAt.mpr
    (fun s => (h.third s).continuousAt)
  exact ((((hk.mul hf).add ((continuous_id'.mul hk').mul hf)).add
    ((continuous_id'.mul hk).mul hf')).div_const _).sub
      ((continuous_const.mul hf'').div_const _)

lemma T_mean : 0 ≤ ∫ s in Ioi (0:ℝ), k s * dilation f s := by
  obtain ⟨b,hb,he⟩ := h.cross_one
  refine le_of_tendsto_of_tendsto (h.boundary_limit (k b))
    (intervalIntegral_tendsto_integral_Ioi 0 h.T_int.integrableOn tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := boundary f k (k b))
    (fun s _ => (h.boundary_deriv (k b) s).differentiableAt.hasDerivAt)
    ((h.boundary_cont (k b)).intervalIntegrable (μ:=volume) 0 t)
  have hz : boundary f k (k b) 0 = 0 := by rw [boundary,(h.fc.derivative 0).deriv]; ring
  rw [hz,sub_zero] at hg
  change boundary f k (k b) t ≤ ∫ s in (0:ℝ)..t, k s * dilation f s
  rw [← hg]
  exact intervalIntegral.integral_mono_on ht ((h.boundary_cont _).intervalIntegrable _ _)
    h.T_int.intervalIntegrable (fun s hs => h.boundary_le hb he hs.1)

end Law
end Tangential.Crest
