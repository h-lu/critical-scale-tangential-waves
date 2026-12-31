module
public import Proofs.Rank.Decay
public import Proofs.Rank.Box

/-! The third budget term has its unique turning point at 31/60.
The test bounds the entire real interval including that point. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set

def bend (x : ℝ) := 4*(7/20-x)*Real.exp (-6*x)
lemma bend_diff (x : ℝ) : HasDerivAt bend (24*(x-31/60)*Real.exp (-6*x)) x := by
  convert (((hasDerivAt_id' x).const_sub (7/20)).const_mul 4).mul
    (((hasDerivAt_id' x).const_mul (-6)).exp) using 1
  · rfl
  · ring
lemma bend_down : AntitoneOn bend (Iic (31/60)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Iic _) (by unfold bend; fun_prop)
    (fun x _ => (bend_diff x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(bend_diff x).deriv]
  have hx' : x ≤ 31/60 := interior_subset hx
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
lemma bend_up : MonotoneOn bend (Ici (31/60)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by unfold bend; fun_prop)
    (fun x _ => (bend_diff x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(bend_diff x).deriv]
  have hx' : 31/60 ≤ x := interior_subset hx
  exact mul_nonneg (by linarith) (Real.exp_pos _).le

lemma enclose_prod {l u x a : ℝ} (h : x ∈ Icc l u) :
    a*x ∈ Icc (min (a*l) (a*u)) (max (a*l) (a*u)) := by
  rcases le_total 0 a with ha|ha
  · exact ⟨le_trans (min_le_left ..) (mul_le_mul_of_nonneg_left h.1 ha),
      le_trans (mul_le_mul_of_nonneg_left h.2 ha) (le_max_right ..)⟩
  · exact ⟨le_trans (min_le_right ..) (mul_le_mul_of_nonpos_left h.2 ha),
      le_trans (mul_le_mul_of_nonpos_left h.1 ha) (le_max_left ..)⟩

lemma bend_enclose (t : ℚ) (a b : ℕ) (hb : 0 < b) (ha : -6*(t:ℝ) = -(a:ℝ)/b) :
    bend t ∈ Icc (↑(minQ t a b) : ℝ) ↑(maxQ t a b) := by
  unfold bend minQ maxQ prodQ
  rw [ha,Rat.cast_min,Rat.cast_max]
  push_cast
  exact enclose_prod ⟨low_le _ _ hb,high_ge _ _ hb⟩

lemma ends (u : ℕ) : bend (rateQ u) ∈ Icc (↑(belowQ u):ℝ) ↑(aboveQ u) := by
  apply bend_enclose _ _ _ (by decide)
  unfold rateQ; push_cast; ring

lemma bend_lo {u v : ℕ} {x : ℝ} (hx : x ∈ Icc (↑(rateQ u):ℝ) ↑(rateQ v)) :
    (loQ u v : ℝ) ≤ bend x := by
  unfold loQ
  dsimp only
  split
  · have hh := bend_enclose (31/60) 31 10 (by decide) (by norm_num)
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
    rw [Rat.cast_min]
    apply le_trans (min_le_right ..)
    refine hh.1.trans ?_
    rcases le_total x (31/60) with h|h
    · exact bend_down h self_mem_Iic h
    · exact bend_up self_mem_Ici h h
  · rename_i hn
    rw [Rat.cast_min]
    by_cases h : (31/60:ℝ) ≤ rateQ u
    · exact (min_le_left ..).trans ((ends u).1.trans (bend_up h (h.trans hx.1) hx.1))
    have h' : (rateQ v:ℝ) ≤ 31/60 := by
      by_contra! h'
      apply hn
      have ha := le_of_not_ge h
      constructor <;> apply (Rat.cast_le (K := ℝ)).mp <;> push_cast
      · exact ha
      · exact h'.le
    exact (min_le_right ..).trans ((ends v).1.trans (bend_down (hx.2.trans h') h' hx.2))

lemma bend_hi {u v : ℕ} {x : ℝ} (hx : x ∈ Icc (↑(rateQ u):ℝ) ↑(rateQ v)) :
    bend x ≤ (hiQ u v : ℝ) := by
  rw [hiQ,Rat.cast_max]
  rcases le_total x (31/60) with h|h
  · exact (bend_down (hx.1.trans h) h hx.1).trans ((ends u).2.trans (le_max_left ..))
  · exact (bend_up h (h.trans hx.2) hx.2).trans ((ends v).2.trans (le_max_right ..))

end Tangential.Rank
