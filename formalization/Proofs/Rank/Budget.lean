module
public import Proofs.Rank.Bend
public import Proofs.Rank.Grid

/-! Real rate intervals and the last half-line. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set
variable {i : Input} {w : Box} {x : ℝ}

lemma rate_cast (i : Input) : (rateQ i.u : ℝ) = i.rate := by
  unfold Input.rate rateQ; push_cast; rfl

lemma rate_nonneg (n : ℕ) : 0 ≤ (rateQ n:ℝ) := by unfold rateQ; positivity
lemma unit_nonneg (n : ℕ) : 0 ≤ (unitQ n:ℝ) := by unfold unitQ; positivity

lemma low_root {a b c z : ℝ} (hz : 0 < z) (hb : 0 ≤ b) (hc : z ≤ c)
    (h : a^2*c ≤ b^2) : a ≤ b/Real.sqrt z := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hz)]
  apply le_of_sq_le_sq _ hb
  rw [mul_pow,Real.sq_sqrt hz.le]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans h

lemma high_root {a b c z : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hc : c ≤ z)
    (h : b^2 ≤ a^2*c) : b/Real.sqrt z ≤ a := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hz)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hz.le]
  exact h.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

lemma Fits.bounds (h : Fits i w) (hx : x ∈ Icc (↑(rateQ i.u):ℝ) ↑(rateQ w.v)) :
    (Rlo i w : ℝ) ≤ budget x ∧ budget x ≤ (Rhi i w : ℝ) ∧
    (unitQ w.S:ℝ) ≤ 1/Real.sqrt (1+5*x/12) := by
  have hx0 := (rate_nonneg _).trans hx.1
  obtain ⟨_,_,ha,hb,hs,_⟩ := h
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hs' := (Rat.cast_le (K := ℝ)).mpr hs
  push_cast at ha' hb' hs'
  have hl := low_root (show 0 < 1+10*x/9 by positivity) (by norm_num)
    (by linarith only [hx.2]) ha'
  have hu := high_root (show 0 < 1+10*x/9 by positivity) (unit_nonneg _) (by linarith only [hx.1]) hb'
  have ht := low_root (a := unitQ w.S) (c := 1+5*(rateQ w.v:ℝ)/12) (show 0 < 1+5*x/12 by positivity) (show (0:ℝ) ≤ 1 by norm_num)
    (by linarith only [hx.2]) (by rwa [one_pow])
  refine ⟨?_,?_,ht⟩
  · unfold Rlo budget
    push_cast
    exact add_le_add (add_le_add hl (by linarith only [hx.1])) (bend_lo hx)
  · unfold Rhi budget
    push_cast
    exact add_le_add (add_le_add hu (by linarith only [hx.2])) (bend_hi hx)

lemma Fits.param (h : Fits i w) : i.param ∈ Icc (1/20:ℝ) (3/2) := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2.1
  unfold parQ at h1 h2
  push_cast at h1 h2
  exact ⟨h1,h2⟩

def BudgetOK (i : Input) (x : ℝ) :=
  0 < budget x ∧ 1/budget x ≤ i.amp ∧
  409/240 - 2*(1/Real.sqrt (1+5*x/12))/budget x ≤ 2*κCone*i.param-κCone^2-1/250

lemma Fits.ok (h : Fits i w) (hx : x ∈ Icc (↑(rateQ i.u):ℝ) ↑(rateQ w.v)) : BudgetOK i x := by
  obtain ⟨hl,hu,hs⟩ := h.bounds hx
  obtain ⟨_,_,_,_,_,hp,hm,hg⟩ := h
  have h1 := (Rat.cast_lt (K := ℝ)).mpr hp
  have h2 := (Rat.cast_le (K := ℝ)).mpr hm
  have h3 := (Rat.cast_le (K := ℝ)).mpr hg
  unfold ampQ at h2
  unfold parQ at h3
  push_cast at h1 h2 h3
  have hb := h1.trans_le hl
  refine ⟨hb,(div_le_iff₀ hb).mpr ?_,le_trans (sub_le_sub_left ?_ _) h3⟩
  · rw [mul_comm]
    exact h2.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  · exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (unit_nonneg _)) hb hu).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hb.le)

def last : Input := ⟨2048,4250010,3000⟩
lemma last_rate : last.rate = 32 := by norm_num [last,Input.rate]
lemma last_param : last.param = 3/2 := by norm_num [last,Input.param]
lemma tail_budget (hx : 32 ≤ x) : 4/17 ≤ budget x := by
  have hq : (4/17:ℚ) ≤ (32-11/5)/125+belowQ 2048 := by decide +kernel
  have hd := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hd
  have he := (ends 2048).1
  rw [show (↑(rateQ 2048):ℝ) = 32 by unfold rateQ; norm_num] at he
  have ht := he.trans (bend_up (by norm_num) (by exact (show 31/60 ≤ (32:ℝ) by norm_num).trans hx) hx)
  have hp : 0 < 1+10*x/9 := by linarith
  unfold budget
  change _ ≤ _ + bend x
  linarith only [hd,ht,hx,Real.sqrt_pos.mpr hp,show 0 < 5/11/Real.sqrt (1+10*x/9) by positivity]

lemma last_ok (hx : 32 ≤ x) : BudgetOK last x := by
  have hp : 0 < budget x := lt_of_lt_of_le (by norm_num) (tail_budget hx)
  refine ⟨hp,(div_le_iff₀ hp).mpr ?_,?_⟩
  · norm_num [Input.amp,last]
    linarith [tail_budget hx]
  · rw [last_param,κCone]
    have ht : 0 < 1+5*x/12 := by linarith
    linarith [show 0 < 2*(1/Real.sqrt (1+5*x/12))/budget x by positivity]

end Tangential.Rank
