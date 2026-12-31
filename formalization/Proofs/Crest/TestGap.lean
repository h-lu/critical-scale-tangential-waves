module
public import Proofs.Crest.Mean

/-! Combining the two derivative signs for every nonpositive spectral parameter. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open NeumannGap

lemma residual_eq (c : Cells) (f T : Line) :
    residual (potential c f) T = Af c.V f T := by
  funext s
  rw [NeumannGap.residual,potential,Af]
  ring

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma T_second_cont : Continuous (deriv (deriv (dilation f))) := by
  rw [funext h.dil_second]
  have hf := h.fc.smooth.continuous
  have hf' := h.fc.smooth.continuous_deriv (by simp)
  have hk' := h.kc.smooth.continuous_deriv (by simp)
  have hf'' : Continuous (deriv (deriv f)) := continuous_iff_continuousAt.mpr
    (fun s => (h.third s).continuousAt)
  exact (continuous_const.mul hf'').add (continuous_id'.mul
    ((((continuous_id'.mul h.lines.slopeV_even.smooth.continuous).mul hf).add
      ((h.lines.V_even.smooth.continuous.sub (continuous_const.mul hf)).mul hf')).add hk'))

lemma T_residual : Continuous (fun s => -Af c.V f (dilation f) s / k s) :=
  (h.T_second_cont.neg.add ((h.lines.V_even.smooth.continuous.sub
    (continuous_const.mul h.fc.smooth.continuous)).mul h.T_diff.continuous)).neg.div
      h.kc.smooth.continuous (fun s => (h.kp s).ne')

lemma T_quotient : Continuous (dilation f / k) :=
  h.T_diff.continuous.div h.kc.smooth.continuous fun s => (h.kp s).ne'

theorem test (hs : ∀ s, 0 < s → deriv (dilation f / k) s < 0 ∧
    0 < deriv (fun t => -Af c.V f (dilation f) t / k t) s) :
    Dilation (potential c f) k (dilation f) := by
  refine ⟨h.T_diff,h.T_d2,h.T_zero,h.T_bound,h.T_slope,h.T_int,h.T_mean,fun l => ?_,fun l hl => ?_⟩
  · unfold NeumannGap.ratio
    rw [residual_eq]
    exact h.T_residual.add (continuous_const.mul h.T_quotient)
  have ha := strictAntiOn_of_deriv_neg (convex_Ici (0:ℝ)) h.T_quotient.continuousOn (by
    rw [interior_Ici]; exact fun s hs' => (hs s hs').1)
  have hb := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ)) h.T_residual.continuousOn (by
    rw [interior_Ici]; exact fun s hs' => (hs s hs').2)
  unfold NeumannGap.ratio
  rw [residual_eq]
  exact fun _ hx _ hy hxy => add_lt_add_of_lt_of_le (hb hx hy hxy)
    (mul_le_mul_of_nonpos_left (ha hx hy hxy).le hl)

theorem coercive (hs : ∀ s, 0 < s → deriv (dilation f / k) s < 0 ∧
    0 < deriv (fun t => -Af c.V f (dilation f) t / k t) s)
    {γ ε : ℝ} (he : 0 < ε) (ht : RankTest c.V f γ ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ u, LineDomain ray u → (∫ s in ray, k s * u.1 s) = 0 →
      b * lineMass ray u ≤ lineQ ray (potential c f) u := by
  obtain ⟨A,d,hA⟩ := h.shifted
  refine NeumannGap.gap hA (NeumannGap.index hA he ht) h.regularK h.kp ?_ (h.test hs)
  rw [residual_eq]
  exact h.comparison

end Law
end Tangential.Crest
