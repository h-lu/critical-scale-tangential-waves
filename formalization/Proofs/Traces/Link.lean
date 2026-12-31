module
public import Proofs.Traces.Coefficients

/-! Matching the comparison functions at each shared frequency. -/
public noncomputable section
namespace Tangential.Certificate
open PeriodLaw Galerkin Set Real Finset

lemma synth_sub (m n : ℕ) (g h : Coeff) (x : Pt) :
    synth m n unit g x - synth m n unit h x =
      synth m n unit (fun i j => g i j-h i j) x := by
  simp only [synth,Int.cast_sub,mul_sub,sum_sub_distrib]

lemma synth_edge {m n : ℕ} {f : ℕ → ℕ → ℤ} {g : Coeff}
    (he : ∀ i < m, endSum n f g i = 0) (x : Pt) (hx : |x.2| = π) :
    synth m n f g x = 0 := by
  have hh (j : ℕ) : cos (j*x.2) = (-1:ℝ)^j := by
    rcases (abs_eq pi_pos.le).mp hx with h|h <;> simp [h,cos_nat_mul_pi]
  rw [synth,sum_comm]
  apply sum_eq_zero
  intro i hi
  have ht := he i (mem_range.mp hi)
  rw [endSum,total_eq] at ht
  have ht' := congrArg (fun z : ℤ => (z:ℝ)) ht
  push_cast at ht'
  rw [← mul_zero (4*cos (i*(π*x.1))),← ht',mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [basis,hh]
  ring

namespace Panel.Legal
variable {v w : Panel} {δ j a d b z : ℝ} (h : v.Legal δ j a)
include h

lemma endpoint_eq {n : ℕ} (hn : v.n+1 ≤ n) (f : ℕ → ℕ → ℤ) (t : ℤ) (p : Pt) :
    v.W f t p = synth 39 n f (endpoint v.u t) p / D := by
  change predict 39 4 v.u f t p = _
  rw [← h.dim]
  exact predict_eq _ (fun i => (h.shape.2 i).trans hn) _ _ _

lemma join_le (g : w.Legal d b z) (hj : v.join w = true) :
    dist (h.curve 1) (g.curve (-1)) ≤ 1/1000 := by
  simp only [join,decide_eq_true_eq] at hj
  let n := max v.n w.n + 1
  have hl : v.n+1 ≤ n := Nat.add_le_add_right (le_max_left ..) _
  have hr : w.n+1 ≤ n := Nat.add_le_add_right (le_max_right ..) _
  have hl' (p : Pt) := h.endpoint_eq hl unit 1 p
  have hr' (p : Pt) := g.endpoint_eq hr unit (-1) p
  simp only [Int.cast_neg,Int.cast_one] at hl' hr'
  apply (BoundedContinuousFunction.dist_le (by norm_num : (0:ℝ) ≤ 1/1000)).mpr
  intro p
  rw [Real.dist_eq,congrFun (h.curve_eq 1) p,congrFun (g.curve_eq (-1)) p,seed_apply,seed_apply]
  split
  · rw [hl',hr',← sub_div,synth_sub,abs_div,abs_of_pos (show (0:ℝ) < D by rw [D_cast]; positivity)]
    refine div_le_iff₀ (by rw [D_cast]; positivity) |>.mpr ((synth_bound _ _).trans ?_)
    rify at hj
    dsimp only [n]
    linarith only [hj]
  norm_num

lemma step {c : Cells} {F : ℝ → Field} {P : Line} {m : Frame c tau}
    (g : w.Legal d b z) (hp : ValleyPath c F P)
    (hs : w.Spectral c.upper d) (hj : v.join w = true) (he : v.lo = w.hi)
    (hd : δ ≤ d) (h₀ : Located m F P v.left (h.curve 1) (δ/6)) :
    Located m F P w.left (g.curve 1) (d/6) := by
  rw [show v.left = w.right by rw [left,he,right]] at h₀
  exact g.descend hp hs (h₀.transfer (by linarith only [h.join_le g hj,h.gap,hd]))

lemma terminal {f : ℕ → ℕ → ℤ} (hf : f = unit ∨ f = angle) (ht : v.terminal = true)
    (p : Pt) (hp : |p.2| = π) : v.W f 1 p = 0 := by
  simp only [Panel.terminal,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at ht
  have he := h.endpoint_eq le_rfl f 1 p
  rw [Int.cast_one] at he
  rw [he,synth_edge _ p hp,zero_div]
  intro i hi
  rcases hf with rfl|rfl
  · exact (ht i hi).1
  exact (ht i hi).2

end Panel.Legal
end Tangential.Certificate
