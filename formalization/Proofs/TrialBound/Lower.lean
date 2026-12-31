module
public import Proofs.TrialBound.Parseval

/-! A four-mode lower bound valid up to both ends of every panel. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Finset

def tableSquare (m n : ℕ) (g : Coeff) : ℤ :=
  totalBound (fun j => totalBound (fun i => weight i j*(g i j)^2) m) n

lemma cast_table (m n : ℕ) (g : Coeff) :
    (tableSquare m n g:ℝ) = squares m n (fun i j => (g i j:ℝ)) := by
  simp [tableSquare,total_eq,squares]

def low (u : Tables) (i j : ℕ) : ℤ :=
  atRow (u[0]?.getD []) i j -
  totalBound (fun p => Int.ofNat (atRow (u[p+1]?.getD []) i j).natAbs) 3

lemma low_le (u : Tables) {t : ℝ} (ht : |t| ≤ 1) (i j : ℕ) :
    (low u i j:ℝ) ≤ coeff 4 u t i j := by
  simp only [low,total_eq,Int.ofNat_eq_natCast,Int.cast_sub,Int.cast_sum,Int.natCast_natAbs,
    Int.cast_abs,coeff,poly,sum_range_succ' (n:=3),pow_zero,one_mul]
  rw [add_comm,sub_eq_add_neg,← sum_neg_distrib]
  apply add_le_add_right
  refine sum_le_sum fun p _ => ?_
  refine le_trans ?_ (neg_abs_le _)
  rw [abs_mul,abs_pow]
  exact neg_le_neg (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht))

def lower (u : Tables) : Coeff := fun i j => max (low u i j) 0

lemma lower_le (m n : ℕ) (u : Tables) {t : ℝ} (ht : |t| ≤ 1) :
    (tableSquare m n (lower u):ℝ) ≤ squares m n (coeff 4 u t) := by
  rw [cast_table]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ?_
  · rw [← sq_abs (coeff _ _ _ _ _)]
    apply pow_le_pow_left₀
    · simp [lower]
    simp only [lower,Int.cast_max,Int.cast_zero]
    exact max_le ((low_le _ ht _ _).trans (le_abs_self _)) (abs_nonneg _)
  rw [weight_eq]
  have := Rect.wt_pos (i,j)
  positivity

def Large (v : Panel) : Prop := D^2 < 4*36*tableSquare 2 2 (lower v.u)

theorem mass_large {v : Panel} {δ j a t : ℝ} (h : v.Legal δ j a) (hb : Large v)
    (ht : |t| ≤ 1) : 1/2 < Trials.N (Trials.value (jetAt v t)) := by
  have hu : ∀ i : ℕ, (v.u[i]?.getD []).length ≤ max 2 (v.n+1) :=
    fun i => (h.shape.2 i).trans (le_max_right ..)
  have hn := norm_predict 39 4 hu t
  have hl := (lower_le 2 2 v.u ht).trans
    (squares_mono (by decide : 2 ≤ 39) (le_max_left 2 (v.n+1)) _)
  unfold Large at hb
  rify at hb
  change 1/2 < Trials.N (physical 1 (predict 39 4 v.u unit t))
  apply lt_of_pow_lt_pow_left₀ 2 (by unfold Trials.N; positivity)
  rw [D_cast] at hb hn
  linarith only [hn,hb,hl]

end Tangential.Certificate.TrialBound
