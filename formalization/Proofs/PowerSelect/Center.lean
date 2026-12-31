module
public import Proofs.PowerSelect.Weights

/-! One observation center for both chains, all available powers and every window up to the current scale. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {e h K m y : ℝ} {n j l : ℕ} {f : Line} {V : ℕ → Line}


def burden (h : ℝ) (n : ℕ) (V : ℕ → Line) (y : ℝ) :=
  ∑ j ∈ Finset.range (n+1), expense h n (V j) y / cost j

lemma burden_cont (hf : ∀ j, Continuous (V j)) : Continuous (burden h n V) :=
  continuous_finsetSum _ fun _ _ => (expense_cont (hf _)).div_const _

lemma burden_nonneg (hf : ∀ j y, 0 ≤ V j y) : 0 ≤ burden h n V y :=
  Finset.sum_nonneg fun _ _ => div_nonneg (expense_nonneg (hf _)) (cost_pos _).le

lemma burden_bound (he : 0 < e) (hf : ∀ j, Continuous (V j))
    (hp : ∀ j, Function.Periodic (V j) e)
    (hb : ∀ j ≤ n, (∫ y in Ico 0 e, V j y) ≤ m) (hm : 0 ≤ m) :
    (∫ y in Ico 0 e, burden h n V y) ≤ 4*m := by
  unfold burden
  rw [integral_finsetSum _ (fun _ _ => ico ((expense_cont (hf _)).div_const _))]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), 4*m*(1 / cost j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [integral_div,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right
        (expense_bound he (hf j) (hp j) (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hm)
        (cost_pos _).le
    _ ≤ 4*m := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) (sum_cost _)

lemma item (hf : ∀ j y, 0 ≤ V j y) (hj : j ≤ n) (hl : l ≤ n) :
    box h (4^l) (V j) y ≤ cost j * 8^l * burden h n V y := by
  have h1 : box h (4^l) (V j) y / 8^l ≤ expense h n (V j) y :=
    Finset.single_le_sum (f := fun i => box h (4^i) (V j) y / 8^i)
      (fun _ _ => div_nonneg (box_nonneg (hf _)) (by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h2 : expense h n (V j) y / cost j ≤ burden h n V y :=
    Finset.single_le_sum (f := fun i => expense h n (V i) y / cost i)
      (fun _ _ => div_nonneg (expense_nonneg (hf _)) (cost_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (div_le_iff₀ (by positivity : 0 < (8:ℝ)^l)).mp
    (h1.trans ((div_le_iff₀ (cost_pos _)).mp h2)) |>.trans_eq (by ring)

theorem choose_center (h : ℝ) (he : 0 < e) (hK : 0 < K)
    (hc : Continuous f) (hp : Function.Periodic f e) (hm : 0 < ∫ y in Ico 0 e, f y)
    (hv : ∀ j, Continuous (V j)) (hpv : ∀ j, Function.Periodic (V j) e)
    (hn : ∀ j y, 0 ≤ V j y) (hb : ∀ j ≤ n, (∫ y in Ico 0 e, V j y) ≤
      K * ∫ y in Ico 0 e, f y) :
    ∃ y ∈ Ico 0 e, 0 < box h 1 f y ∧ ∀ j ≤ n, ∀ l ≤ n,
      box h (4^l) (V j) y ≤ 3*K * cost j * 8^l * box h 1 f y := by
  have ht : ∃ y ∈ Ico 0 e, burden h n V y < 3*K * box h 1 f y := by
    by_contra! ha
    have hs := setIntegral_mono_on (ico (continuous_const.mul (box_continuous hc)))
      (ico (burden_cont hv)) measurableSet_Ico ha
    simp only [Pi.mul_apply] at hs
    rw [integral_const_mul,average he zero_le_one hc hp] at hs
    linarith only [hs.trans (burden_bound he hv hpv hb (mul_pos hK hm).le),mul_pos hK hm]
  obtain ⟨y,hy,ht⟩ := ht
  refine ⟨y,hy,pos_of_mul_pos_right ((burden_nonneg hn).trans_lt ht) (by positivity),
    fun j hj l hl => ?_⟩
  have := cost_pos j
  exact (item hn hj hl).trans ((mul_le_mul_of_nonneg_left ht.le (by positivity)).trans_eq
    (by ring))

end Tangential.PowerSelect
