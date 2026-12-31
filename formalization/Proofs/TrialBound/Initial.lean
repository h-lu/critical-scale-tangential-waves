module
public import Proofs.TrialBound.Middle

/-! Exact initial masses, using the pure first harmonic to discard the other angular rows. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart Finset

def initial (s : Bool) : Coeff := endpoint (chart.u s) (-1)

lemma initial_norm (s : Bool) :
    Trials.N (chart.w s 0)^2 * (D:ℝ)^2 = 36 * (tableSquare 51 13 (initial s):ℝ) := by
  have he : coeff 7 (chart.u s) (r 0) = fun i j => (initial s i j:ℝ) := by
    ext i j
    simp [coeff,poly,initial,endpoint,combine,total_eq,(verified s).dim,r]
  have h := norm_predict 51 7 (n:=13) (u:=chart.u s) (verified s).shape.2 (r 0)
  rw [he] at h
  rw [cast_table]
  exact h

lemma X_mass : 2 < Trials.N (chart.w false 0) := by
  have h : 4*D^2 < 36*tableSquare 3 1 (initial false) := by decide +kernel
  rify at h
  have hl : (tableSquare 3 1 (initial false):ℝ) ≤ tableSquare 51 13 (initial false) := by
    rw [cast_table,cast_table]
    exact squares_mono (by decide) (by decide) _
  have hh := initial_norm false
  apply lt_of_pow_lt_pow_left₀ 2 (by unfold Trials.N; positivity)
  rw [D_cast] at h hh
  linarith only [h,hh,hl]

def firstSquare := totalBound (fun i => weight i 1 * (initial true i 1)^2) 51

lemma initial_row : tableSquare 51 13 (initial true) = firstSquare := by
  simp only [tableSquare,firstSquare,total_eq]
  rw [sum_eq_single_of_mem 1 (by decide : 1 ∈ range 13)]
  intro j hj hne
  refine sum_eq_zero fun i hi => ?_
  rw [initial,(start_coeff (mem_range.mp hi) (mem_range.mp hj)).2 hne]
  simp

lemma G_mass : 0.99 < Trials.N (chart.w true 0) ∧ Trials.N (chart.w true 0) < 1.01 := by
  have h : 99^2*D^2 < 100^2*36*firstSquare ∧ 100^2*36*firstSquare < 101^2*D^2 := by
    decide +kernel
  rify at h
  have hh := initial_norm true
  rw [initial_row,D_cast] at hh
  rw [D_cast] at h
  constructor <;> apply lt_of_pow_lt_pow_left₀ 2 (by first | positivity | unfold Trials.N; positivity) <;>
    linarith only [hh,h.1,h.2]

lemma chart_poly (s : Bool) : Trials.PolynomialTrial 6 (curve s) := by
  have he : r = fun t => t*10 + (-1) := by ext t; unfold r; ring
  unfold curve Chart.Data.w Chart.Data.W
  rw [he]
  exact polynomial 6 (verified s).trace _ _

lemma half_x (t : ℝ) : Period (chart.w false t) π := by
  rw [Period,verifiedX.half]
  simp [Chart.sign]

lemma half_y (t : ℝ) : shift (chart.w true t) π = -chart.w true t := by
  rw [verifiedY.half]
  simp [Chart.sign]

end Tangential.Certificate.TrialBound
