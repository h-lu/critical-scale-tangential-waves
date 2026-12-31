module
public import Proofs.GrowthRate.Select
public import Proofs.TubeLimit.Extract

/-! Uniform tangential estimates on a family of section germs, with a fixed normal weight. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {ι : Type*}

def Jets (l : Filter ι) (n : ℕ) (w : ι → ℝ) (F : ι → Line) :=
  ∀ k ≤ n, ∃ C > 0, ∀ᶠ i in l, |iteratedDeriv k (F i) 0| ≤ C * w i

def Regular (l : Filter ι) (F : ι → Line) :=
  ∀ᶠ i in l, ContDiffAt ℝ ∞ (F i) 0

variable {l : Filter ι} {w v : ι → ℝ} {F G : ι → Line} {n : ℕ}

lemma Regular.mul (h : Regular l F) (k : Regular l G) : Regular l (F*G) := by
  filter_upwards [h,k] with i hi hj using hi.mul hj

lemma Jets.get (h : Jets l n w F) (k : ℕ) :
    ∃ C > 0, ∀ᶠ i in l, k ≤ n → |iteratedDeriv k (F i) 0| ≤ C * w i := by
  by_cases hk : k ≤ n
  · obtain ⟨C,hC,hh⟩ := h k hk
    exact ⟨C,hC,hh.mono fun _ hi _ => hi⟩
  exact ⟨1,one_pos,Eventually.of_forall fun _ he => (hk he).elim⟩

lemma Jets.mul (h : Jets l n w F) (k : Jets l n v G)
    (hf : Regular l F) (hg : Regular l G) : Jets l n (w*v) (F*G) := by
  intro m hm
  choose A hA ha using h.get
  choose B hB hb using k.get
  let Q := fun j => (m.choose j : ℝ) * A j * B (m-j)
  have hq (j) : 0 ≤ Q j := by
    have := hA j
    have := hB (m-j)
    unfold Q; positivity
  refine ⟨(∑ j ∈ Finset.range (m+1), Q j)+1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hq j) one_pos,?_⟩
  have h₁ := (eventually_all_finite (finite_Iic m)).mpr fun j _ => ha j
  have h₂ := (eventually_all_finite (finite_Iic m)).mpr fun j _ => hb j
  filter_upwards [hf,hg,h₁,h₂] with i df dg H K
  have hw := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (H m self_mem_Iic hm)) (hA m)
  have hv := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (K m self_mem_Iic hm)) (hB m)
  change |iteratedDeriv m (fun x => F i x * G i x) 0| ≤ _ * (w i*v i)
  rw [iteratedDeriv_fun_mul (df.of_le (by simp)) (dg.of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hw hv)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have ht := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [abs_mul,abs_mul,Nat.abs_cast]
  have := hA j
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (H j ht (ht.trans hm)) (by positivity))
    (K (m-j) (Nat.sub_le ..) (by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold Q; ring

end Tangential.SectionJets

