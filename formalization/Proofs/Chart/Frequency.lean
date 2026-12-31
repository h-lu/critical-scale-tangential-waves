module
public import Proofs.Chart.Power
public import Proofs.Chart.Verified

/-! Scalar frequency square on the amplitude segment. The affine
part controls the slope, and all higher terms have small variation. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Finset Real

def Data.freq (v : Data) (t : ℝ) := poly 7 (fun i => (v.L i:ℝ)) (r t) / D

lemma lambdas : chart.lam =
    [2682447511077570000, -60947531061400000, -766956848120000,
      -20371015180000, -739958580000, -30985980000, -1401110000] := rfl

lemma length_lam : chart.lam.length = 7 := rfl

lemma freq_eq (t : ℝ) : chart.freq t =
    (2682447511077570000 - 60947531061400000*r t - 766956848120000*r t^2 -
      20371015180000*r t^3 - 739958580000*r t^4 - 30985980000*r t^5 -
      1401110000*r t^6)/10^18 := by
  norm_num [Data.freq,poly,sum_range_succ,Data.L,lambdas,D_cast]
  ring

lemma freq_at_start : 273/100 ≤ chart.freq 0 ∧ chart.freq 0 ≤ 275/100 := by
  rw [freq_eq]; norm_num [r]

lemma freq_at_left : 26249/10000 ≤ chart.freq (193/1000) := by rw [freq_eq]; norm_num [r]
lemma freq_at_right : chart.freq (195/1000) ≤ 26239/10000 := by rw [freq_eq]; norm_num [r]
lemma freq_at_end : 262/100 ≤ chart.freq (1/5) := by rw [freq_eq]; norm_num [r]

variable {t u : ℝ}

set_option maxHeartbeats 500000 in
lemma freq_slope (ht : t ∈ seg) (hu : u ∈ seg) (htu : t ≤ u) :
    (u-t)/2 ≤ chart.freq t - chart.freq u ∧ chart.freq t - chart.freq u ≤ 13/20*(u-t) := by
  have hh (i : ℕ) := abs_le.mp (pow_lip ht hu i)
  rw [freq_eq,freq_eq]
  have h₁ : r t-r u = 10*(t-u) := by unfold r; ring
  have h₂ := hh 2
  have h₃ := hh 3
  have h₄ := hh 4
  have h₅ := hh 5
  have h₆ := hh 6
  norm_num [abs_of_nonpos (sub_nonpos.mpr htu)] at h₂ h₃ h₄ h₅ h₆
  constructor <;> linarith only [htu,h₁,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

lemma freq_lip (ht : t ∈ seg) (hu : u ∈ seg) :
    |chart.freq t - chart.freq u| ≤ 13/20*|t-u| := by
  wlog htu : t ≤ u generalizing t u
  · rw [abs_sub_comm,abs_sub_comm t]
    exact this hu ht (le_of_not_ge htu)
  obtain ⟨ha,hb⟩ := freq_slope ht hu htu
  rw [abs_of_nonneg (show 0 ≤ chart.freq t - chart.freq u by linarith),
    abs_of_nonpos (sub_nonpos.mpr htu),neg_sub]
  exact hb

lemma freq_move (ht : t ∈ seg) : |chart.freq t - chart.freq 0| ≤ 13/100 := by
  have h := freq_lip ht start
  rw [sub_zero,abs_of_nonneg ht.1] at h
  linarith only [h,ht.2]

lemma freq_range (ht : t ∈ seg) : 262/100 ≤ chart.freq t ∧ chart.freq t ≤ 275/100 := by
  have hl := (freq_slope ht (show 1/5 ∈ seg from ⟨by norm_num,le_rfl⟩) ht.2).1
  have hr := (freq_slope start ht ht.1).1
  constructor
  · linarith only [hl,ht.2,freq_at_end]
  linarith only [hr,ht.1,freq_at_start.2]

end Tangential.Certificate.Chart
