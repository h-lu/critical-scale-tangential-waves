module
public import Proofs.PowerSelect.Average

/-! Polynomial allowances for the iteration count and geometric allowances for the window length. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {e h K m y : ℝ} {n j l : ℕ} {f : Line} {V : ℕ → Line}

def cost (j : ℕ) : ℝ := ((j:ℝ)+1)*(j+2)

lemma cost_pos (j) : 0 < cost j := by unfold cost; positivity

lemma ico (hf : Continuous f) : IntegrableOn f (Ico 0 e) :=
  hf.integrableOn_Icc.mono_set Ico_subset_Icc_self

lemma sum_cost (n : ℕ) : ∑ j ∈ Finset.range n, 1 / cost j ≤ 1 := by
  have he (j : ℕ) : 1 / cost j = 1 / ((j:ℝ)+1) - 1 / (((j+1:ℕ):ℝ)+1) := by
    unfold cost
    push_cast
    field_simp
    ring
  simp_rw [he]
  rw [Finset.sum_range_sub' (fun j => 1 / ((j:ℝ)+1))]
  simpa using (show 0 ≤ 1/((n:ℝ)+1) by positivity)

lemma sum_window (n : ℕ) : ∑ l ∈ Finset.range n, (4:ℝ)^l / 8^l ≤ 2 := by
  have he (l : ℕ) : (4:ℝ)^l / 8^l =
      2*(4/8:ℝ)^l - 2*(4/8:ℝ)^(l+1) := by rw [← div_pow,pow_succ]; ring
  simp_rw [he]
  rw [Finset.sum_range_sub' (fun l => 2*(4/8:ℝ)^l),pow_zero,mul_one]
  exact sub_le_self _ (by positivity)

def expense (h : ℝ) (n : ℕ) (f : Line) (y : ℝ) :=
  ∑ l ∈ Finset.range (n+1), box h (4^l) f y / 8^l

lemma expense_cont (hf : Continuous f) : Continuous (expense h n f) :=
  continuous_finsetSum _ fun _ _ => (box_continuous hf).div_const _

lemma expense_nonneg (hf : ∀ y, 0 ≤ f y) : 0 ≤ expense h n f y :=
  Finset.sum_nonneg fun _ _ => div_nonneg (box_nonneg hf) (by positivity)

lemma expense_bound (he : 0 < e) (hf : Continuous f) (hp : Function.Periodic f e)
    (hb : (∫ y in Ico 0 e, f y) ≤ m) (hm : 0 ≤ m) :
    (∫ y in Ico 0 e, expense h n f y) ≤ 4*m := by
  unfold expense
  rw [integral_finsetSum _ (fun _ _ => ico ((box_continuous hf).div_const _))]
  calc
    _ ≤ ∑ l ∈ Finset.range (n+1), 2*m*(4^l / 8^l) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [integral_div,average he (by positivity) hf hp]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ (2:ℝ)*4^l)) (by positivity : 0 ≤ (8:ℝ)^l)).trans_eq (by ring)
    _ ≤ 4*m := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_window _) (by positivity : 0 ≤ 2*m)).trans_eq
        (by ring)

end Tangential.PowerSelect
