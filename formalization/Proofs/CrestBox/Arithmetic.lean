module
public import Proofs.CrestBox.Machine
public import Proofs.Rank.Decay
public import Proofs.Crest.Tail

/-! Directed rounding in the fixed-point scale. Only the lower exponential from the existing rank proof is needed. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest

def r (a : ℕ) := (a:ℝ) / S
lemma S_pos : 0 < (S:ℝ) := by norm_num [S]
lemma nonneg (a : ℕ) : 0 ≤ r a := by unfold r; positivity
lemma pos {a : ℕ} (h : 0 < a) : 0 < r a := div_pos (by positivity) S_pos
lemma le {a b : ℕ} : r a ≤ r b ↔ a ≤ b := by rw [r,r,div_le_div_iff_of_pos_right S_pos]; norm_cast
lemma lt {a b : ℕ} : r a < r b ↔ a < b := by rw [r,r,div_lt_div_iff_of_pos_right S_pos]; norm_cast

@[simp] lemma zero : r 0 = 0 := by simp [r]
@[simp] lemma one : r S = 1 := div_self S_pos.ne'
lemma add (a b : ℕ) : r (a+b) = r a+r b := by rw [r,r,r,Nat.cast_add,add_div]
lemma times (n a : ℕ) : r (n*a) = n*r a := by rw [r,r,Nat.cast_mul,mul_div_assoc]
lemma sub {a b : ℕ} (h : b ≤ a) : r (a-b) = r a-r b := by rw [r,r,r,Nat.cast_sub h,sub_div]
lemma trunc (a b : ℕ) : r (a-b) = max 0 (r a-r b) := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero,max_eq_left (sub_nonpos.mpr (le.mpr h))]
  rw [sub h,max_eq_right (sub_nonneg.mpr (le.mpr h))]
lemma minimum (a b : ℕ) : r (min a b) = min (r a) (r b) := by simp [r,← min_div_div_right S_pos.le]
lemma maximum (a b : ℕ) : r (max a b) = max (r a) (r b) := by simp [r,← max_div_div_right S_pos.le]

lemma floor (a b : ℕ) (hb : 0 < b) : r (a/b) ≤ r a / b := by
  have h := Rank.floor_le a b
  rw [le_div_iff₀ (by positivity : 0 < (b:ℝ)),r,r,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h S_pos.le
lemma ceil (a b : ℕ) (hb : 0 < b) : r a / b ≤ r (a/b+1) := by
  rw [div_le_iff₀ (by positivity : 0 < (b:ℝ)),r,r,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Rank.ceil_ge _ _ hb) S_pos.le

lemma down_le (a b : ℕ) : r (down a b) ≤ r a * r b := by
  refine (floor (a*b) S (by decide)).trans_eq ?_
  rw [r,r,r,Nat.cast_mul]
  ring
lemma up_ge (a b : ℕ) : r a * r b ≤ r (up a b) := by
  refine le_trans ?_ (ceil (a*b) S (by decide))
  rw [r,r,r,Nat.cast_mul]
  exact le_of_eq (by ring)

lemma quo_le (a b : ℕ) (hb : 0 < r b) : r (quo a b) ≤ r a / r b := by
  have h : 0 < b := lt.mp (by rwa [zero])
  refine (floor (a*S) b h).trans_eq ?_
  rw [r,r,r,Nat.cast_mul]
  have := S_pos
  field_simp

lemma over_ge (a b : ℕ) (hb : 0 < r b) : r a / r b ≤ r (aboveDiv a b) := by
  have h : 0 < b := lt.mp (by rwa [zero])
  refine le_trans ?_ (ceil (a*S) b h)
  rw [r,r,r,Nat.cast_mul]
  have := S_pos
  exact le_of_eq (by field_simp)

end Tangential.CrestBox
