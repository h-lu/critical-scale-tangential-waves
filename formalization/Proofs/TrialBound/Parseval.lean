module
public import Proofs.TrialBound.Equation

/-! An exact finite cosine norm formula in the normalization of Lemma 6.2. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Finset Spectral

def mult (i : ℕ) : ℤ := if i = 0 then 2 else 1
def weight (i j : ℕ) := mult i * mult j

lemma weight_eq (i j : ℕ) : (weight i j:ℝ) = 4 * (Rect.wt (i,j):ℝ)⁻¹ := by
  simp only [weight,mult,Rect.wt,Rect.mult]
  split_ifs <;> norm_num

def coeff (n : ℕ) (u : Tables) (t : ℝ) (i j : ℕ) :=
  poly n (fun p => (atRow (u[p]?.getD []) i j:ℝ)) t

def squares (m n : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range n, ∑ i ∈ range m, (weight i j:ℝ)*g i j^2

def amplitudes (g : ℕ → ℕ → ℝ) : Rect.Idx → ℝ :=
  fun a => 4*g a.2 a.1 / D

variable {m n l : ℕ} {u : Tables}

lemma series_on_square (m l : ℕ) (hu : ∀ i : ℕ, (u[i]?.getD []).length ≤ n) (t : ℝ) :
    onSquare (predict m l u unit t) =
    Rect.comb ((range n) ×ˢ (range m)) Prod.swap (amplitudes (coeff l u t)) := by
  ext p
  simp only [onSquare,predict,poly,eval_eq m (hu _) unit,synth,unit,Int.cast_one,one_mul,
    Rect.comb,Finset.sum_product,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,amplitudes,
    Rect.e,Rect.C,Prod.swap,basis,coeff,mul_sum,Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem norm_predict (m l : ℕ) (hu : ∀ i : ℕ, (u[i]?.getD []).length ≤ n) (t : ℝ) :
    Trials.N (physical 1 (predict m l u unit t))^2 * (D:ℝ)^2 =
      36 * squares m n (coeff l u t) := by
  have hr : InjOn (Prod.swap : Rect.Idx → Rect.Idx) ((range n) ×ˢ (range m) : Finset _) :=
    Prod.swap_injective.injOn
  rw [trial_square,series_on_square _ _ hu,Rect.M_comb_sq hr,Finset.sum_product,
    squares,show (36:ℝ) = 9*4 by norm_num]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  simp only [amplitudes,Prod.swap,weight_eq,D_cast]
  ring

lemma squares_mono {m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (g : ℕ → ℕ → ℝ) :
    squares m n g ≤ squares m' n' g := by
  have h (i j : ℕ) : 0 ≤ (weight i j:ℝ)*g i j^2 := by
    rw [weight_eq]
    have := Rect.wt_pos (i,j)
    positivity
  exact (sum_le_sum (s:=range n) fun j _ => sum_le_sum_of_subset_of_nonneg
    (range_mono hm) (fun i _ _ => h i j)).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono hn) (fun j _ _ => sum_nonneg fun i _ => h i j))

end Tangential.Certificate.TrialBound
