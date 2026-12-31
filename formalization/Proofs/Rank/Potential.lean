module
public import Proofs.Rank.Grid
public import Proofs.Moments.Envelope

/-! Bounds to the right of a certified node, including the final ray. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set
variable {c : Cells} {i : Input} {s : Geom}

lemma pos_nonneg (j : ℕ) : 0 ≤ pos j := by unfold pos; positivity
lemma pos_next (s : Geom) : pos s.next.j = pos s.j+1/96 := by
  simp [pos,Geom.next]; ring

lemma monotoneV (hc : c.Lines) : MonotoneOn c.V (Ici 0) := by
  intro x hx y _ h
  have hp := hc.v₀_pos
  apply div_le_div_of_nonneg_right _ hp.le
  refine mul_le_mul_of_nonneg_left (hc.isUpper.mono.monotoneOn ?_ ?_ ?_) (by norm_num)
  · exact div_nonneg hx (by positivity)
  · exact div_nonneg (le_trans hx h) (by positivity)
  · exact div_le_div_of_nonneg_right h (by positivity)

lemma base_le (hc : c.Lines) (j : ℕ) : (base j:ℝ) / 1000000 ≤ c.V (pos j) := by
  rw [base,Nat.cast_max,← max_div_div_right (by norm_num)]
  refine max_le ?_ ?_
  · by_cases hh : P*j^4 ≤ P*(80*H^4+20*j^2*H^2)
    · have hf := floor_le (P*(80*H^4+20*j^2*H^2)-P*j^4) (80*H^4)
      rw [Nat.cast_sub hh] at hf
      apply le_trans _ (hc.V_lower _)
      norm_num [pos,P,H] at hf ⊢
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hh)]
      simp only [Nat.zero_div,Nat.cast_zero,zero_div]
      exact le_trans (by norm_num) (hc.V_min _)
  · apply le_trans _ (hc.V_linear _)
    apply Real.le_sqrt_of_sq_le
    have hh := floor_le (866000*j) H
    rw [Nat.cast_mul] at hh
    have he : ((↑(866000*j/H:ℕ):ℝ)/1000000) ≤ 866/1000*pos j := by
      norm_num [H,pos] at hh ⊢
      linarith
    calc
      _ ≤ (866/1000*pos j)^2 := pow_le_pow_left₀ (by positivity) he _
      _ ≤ _ := by nlinarith [sq_nonneg (pos j)]

def value (i : Input) (s : Geom) : ℝ := (pot i s:ℝ)/1000000
def cost (V g : Line) (γ : ℝ) : Line := fun x => V x - 2*g x - γ^2 - 1/250

lemma Grid.offset (h : Grid i s) : value i s + i.param^2 + 19/1000 +
    2*i.amp*gaussian i.rate (pos s.j) ≤ (base s.j:ℝ)/1000000 := by
  have hh := mul_le_mul_of_nonneg_left h.estimate.2.2
    (show (0:ℝ) ≤ 2*i.amp by unfold Input.amp; positivity)
  have hg := ceil_ge (i.g*i.g) 4 (by decide)
  have ht := ceil_ge (2*i.m*s.top.y) D (by decide)
  unfold value pot Input.param
  unfold Input.amp fp at hh
  unfold Input.amp
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  push_cast at hg ht ⊢
  norm_num [D] at ht hh ⊢
  linarith

lemma Grid.cost_le (hc : c.Lines) (h : Grid i s) {g : Line} (hg : ∀ x, g x ≤ i.amp * gaussian i.rate x)
    {x : ℝ} (hx : pos s.j ≤ x) : value i s+3/200 ≤ cost c.V g i.param x := by
  have ht : 0 ≤ i.rate := by unfold Input.rate; positivity
  have h1 := pos_nonneg s.j
  have h2 := sq_le_sq₀ h1 (h1.trans hx) |>.mpr hx
  have h3 : gaussian i.rate x ≤ gaussian i.rate (pos s.j) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h2 ht]
  have h4 := (hg x).trans (mul_le_mul_of_nonneg_left h3 (by unfold Input.amp; positivity))
  have h5 := (base_le hc s.j).trans (monotoneV hc h1 (h1.trans hx) hx)
  unfold cost
  linarith only [h4,h5,h.offset]

lemma Grid.tail (h : Grid i s) (he : s.hi.y * 1000000000 ≤ D) :
    Egauss (pos s.j) ≤ 1/1000000000 := by
  apply h.estimate.2.1.trans
  unfold fp
  rw [div_le_div_iff₀ D_pos (by norm_num),one_mul]
  exact_mod_cast he

end Tangential.Rank
