module
public import Proofs.TrialBound.Transfer

/-! Half-strip angular estimates for both trials and their ordinary derivatives. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart Tangential.Small Spectral

def angular (s : Bool) (t : ℝ) := series 7 (verified s).terms t

lemma angular_eq (s : Bool) (t : ℝ) :
    Trials.K (curve s t) = physical 1 (chart.W s angle t) := K_eq ((verified s).modes t)

lemma angular_profile (s : Bool) (t : ℝ) :
    Profile (angular s t) (Trials.K (curve s t)) := by
  rw [angular_eq]
  refine ⟨?_,_,chart.cont s angle t,chart.even s angle t,
    mirror_y ((verified s).modes t).toModes,rfl⟩
  rw [show chart.W s angle t = fun p => series 7 (fun i => chart.term s angle i p) t
    from funext (chart.W_series s angle t)]
  exact rep_series ((verified s).k_rep) t

variable {t : ℝ}

lemma angular_x (ht : t ∈ seg) : Trials.N (Trials.K (curve false t)) < 0.08 := by
  have he : ‖angular false t‖ ≤ 280/1000 :=
    (series_le ht verifiedX.k_bound).trans verifiedX.limits.ang
  exact (angular_profile false t).norm_le.trans_lt ((div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 3.51)).trans_lt (by norm_num))

lemma angular_y (ht : t ∈ seg) :
    Trials.N (Trials.K (curve true t) - chart.w true 0) < 0.02 := by
  have he : ‖angular true t - angular true 0‖ ≤ 2*(25/1000) :=
    (series_move (n:=6) ht start verifiedY.k_bound).trans
      (mul_le_mul_of_nonneg_left verifiedY.limits.tailK (by norm_num))
  have h := ((angular_profile true t).sub (angular_profile true 0)).norm_le
  rw [show Trials.K (curve true 0) = chart.w true 0 from K_start] at h
  exact h.trans_lt ((div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 3.51)).trans_lt (by norm_num))

lemma angular_speed (s : Bool) (ht : t ∈ seg) :
    Trials.N (Trials.trialPrime (Trials.K ∘ curve s) t) < 1 := by
  have hd (p : Pt) : Differentiable ℝ (fun u => Trials.K (curve s u) p) := by
    simp only [angular_eq]
    exact physical_diff (F:=chart.W s angle) (W_diff s angle) p
  have hl (u) (hu : u ∈ seg) : ‖angular s u - angular s t‖ ≤ 2*|u-t| :=
    (series_lip hu ht (verified s).k_bound).trans
      (mul_le_mul_of_nonneg_right (verified s).limits.kSpeed (abs_nonneg _))
  exact (Profile.speed (F:=Trials.K ∘ curve s) (angular_profile s) ht
    (by norm_num : (0:ℝ) ≤ 2) (fun p => hd p t) hl).2.trans_lt (by norm_num)

end Tangential.Certificate.TrialBound
