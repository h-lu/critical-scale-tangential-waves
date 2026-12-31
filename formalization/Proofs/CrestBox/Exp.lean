module
public import Proofs.CrestBox.Arithmetic

/-! Outward bounds for positive exponential factors, using the certified negative-exponential bound by reciprocation. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest

lemma monotone_round (n : ℕ) : Monotone (Rank.square Rank.dn n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro a b hab
    rw [Rank.square,Rank.square,Rank.dn,Rank.dn]
    exact Nat.div_le_div_right (Nat.mul_le_mul (ih hab) (ih hab))

lemma low_pos {a : ℕ} (ha : r a ≤ 4) : 0 < Rank.low a S := by
  have h : a ≤ 4*S := le.mp (by rw [times,one,mul_one,Nat.cast_ofNat]; exact ha)
  refine (show 0 < Rank.low (4*S) S by decide +kernel).trans_le ?_
  exact monotone_round _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)))

lemma raise_ge (n a : ℕ) (ha : r a ≤ 4) : r n*exp (r a) ≤ r (raise n a) := by
  have h := Rank.low_le a S (by decide)
  rw [neg_div,Real.exp_neg] at h
  change Rank.fp (Rank.low a S) ≤ (exp (r a))⁻¹ at h
  have hb : 0 < Rank.fp (Rank.low a S) := div_pos (Nat.cast_pos.mpr (low_pos ha)) Rank.D_pos
  refine (mul_le_mul_of_nonneg_left ((le_inv_comm₀ (exp_pos _) hb).mpr h)
    (nonneg n)).trans ?_
  refine le_trans ?_ (ceil (n*Rank.D) (Rank.low a S) (low_pos ha))
  rw [Rank.fp,r,r,Nat.cast_mul,inv_div]
  exact le_of_eq (by ring)

lemma div_cap (a b : ℕ) (hb : 0 < b) : r (a/b+1) ≤ r a/b+1/S := by
  rw [add]
  exact add_le_add (floor a b hb) (by simp [r])

lemma up_cap (a b : ℕ) : r (up a b) ≤ r a*r b+1/S := by
  rw [up,add]
  exact add_le_add (down_le a b) (by simp [r])

lemma err : (1:ℝ)/S < 1/1000000 := by norm_num [S]

end Tangential.CrestBox
