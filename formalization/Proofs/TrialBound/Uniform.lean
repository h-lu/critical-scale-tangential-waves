module
public import Proofs.TrialBound.Frequency

/-! Uniform bounds and strict speed of the two physical profiles. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart Finset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
lemma strict_cost (s : Bool) :
    100*chart.cost s unit < (if s then 181 else 340)*D ∧
    200*chart.tail s unit < 13*D ∧ chart.der s unit < D := by
  cases s <;> decide +kernel

set_option maxHeartbeats 500000 in
lemma strict_limits (s : Bool) :
    (∑ i ∈ range 7, chart.costU s unit i) < Chart.Data.boxSize s ∧
    2 * (∑ i ∈ range 6, chart.costU s unit (i+1)) < 0.13 ∧
    (∑ i ∈ range 7, 10*(i:ℝ)*chart.costU s unit i) < 1 := by
  obtain ⟨ha,hb,hc⟩ := strict_cost s
  simp only [Chart.Data.cost,Chart.Data.tail,Chart.Data.der,total_eq,Int.ofNat_eq_natCast] at ha hb hc
  rify at ha hb hc
  simp only [D_cast] at ha hb hc
  simp only [Chart.Data.costU,D_cast,← mul_div_assoc,← sum_div,Chart.Data.boxSize]
  refine ⟨?_,?_,?_⟩
  · cases s <;> norm_num at ha ⊢ <;> linarith only [ha]
  · linarith only [hb]
  linarith only [hc]

variable {t : ℝ}
lemma uniform (s : Bool) (ht : t ∈ seg) :
    Trials.sup (chart.w s t) < Chart.Data.boxSize s := by
  refine lt_of_le_of_lt (sup_physical ?_) (strict_limits s).1
  intro p
  rw [Chart.Data.W_series,← Real.norm_eq_abs]
  exact series_le ht (chart.term_norm s unit p)

lemma uniform_move (ht : t ∈ seg) :
    Trials.sup (chart.w false t - chart.w false 0) < 0.13 := by
  refine lt_of_le_of_lt (sup_le ?_) (strict_limits false).2.1
  intro p
  simp only [Pi.sub_apply,Chart.Data.w,physical_apply]
  split
  · rw [Chart.Data.W_series,Chart.Data.W_series,← Real.norm_eq_abs]
    exact series_move (n:=6) ht start (chart.term_norm false unit _)
  simp only [sub_zero,abs_zero]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => chart.costU_pos ..)

lemma uniform_speed (s : Bool) (ht : t ∈ seg) :
    Trials.sup (Trials.trialPrime (Trials.value ∘ curve s) t) < 1 := by
  refine lt_of_le_of_lt (sup_le ?_) (strict_limits s).2.2
  have hp : 0 ≤ ∑ i ∈ range 7, 10*(i:ℝ)*chart.costU s unit i :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (chart.costU_pos ..)
  intro p
  apply speed ht hp
  intro u hu
  simp only [Function.comp_apply,value,Chart.Data.w,physical_apply]
  split
  · rw [Chart.Data.W_series,Chart.Data.W_series,← Real.norm_eq_abs]
    exact series_lip hu ht (chart.term_norm s unit _)
  rw [sub_zero,abs_zero]
  exact mul_nonneg hp (abs_nonneg _)

end Tangential.Certificate.TrialBound
