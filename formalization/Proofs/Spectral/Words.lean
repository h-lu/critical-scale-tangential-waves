module
public import Proofs.Spectral.Batches
public import Proofs.Certificate.Carry

/-! Exact arithmetic for compressed rows. Negative entries are
allowed both in the trial and in the proposed square factor. -/
public section
namespace Tangential.Spectral
open Certificate Finset

lemma decode_bound (v i : ℕ) : |decode v i| ≤ 2*10^17 := by
  have h := Nat.mod_lt (v / 2^(58*i)) (by decide : 0 < 2^58)
  simp only [decode,abs_le,Int.ofNat_eq_natCast]
  omega

lemma comp_bound (u : Table) (i j : ℕ) : |comp u i j| ≤ 10^18 := by
  unfold comp
  dsimp only
  apply le_trans (abs_add_le ..)
  apply le_trans (add_le_add (abs_add_le ..) (decode_bound ..))
  apply le_trans (add_le_add (add_le_add (abs_add_le ..) (decode_bound ..)) le_rfl)
  exact (add_le_add (add_le_add (add_le_add (decode_bound ..) (decode_bound ..))
    le_rfl) le_rfl).trans (by norm_num)

lemma weight_range (i : ℕ) : 1 ≤ weight i ∧ weight i ≤ 4 := by
  unfold weight mult
  split_ifs <;> norm_num

lemma word_eq (f : ℕ → ℤ) (n : ℕ) :
    word f n = ∑ i ∈ range n, f i * codes i := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word,ih,sum_range_succ]

lemma sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,ih,sum_range_succ]

lemma carries_sum {b j : ℕ} (s : Finset ℕ) (f : ℕ → ℤ) :
    Carries b j (∑ i ∈ s, f i * digits b i)
      (∑ i ∈ s, if i = j then f i else 0) (∑ i ∈ s, |f i|) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero ..
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (Carries.term ..).add ih

lemma word_digit {n j : ℕ} {f : ℕ → ℤ} (hn : n ≤ 200) (hj : j < n)
    (hf : ∀ i, i < n → |f i| ≤ 10^41) :
    digit 160 j (word f n) = f j := by
  have h := carries_sum (b:=160) (j:=j) (range n) f
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr hj)] at h
  rw [word_eq]
  apply h.read
  have he : ∑ i ∈ range n, |f i| ≤ ∑ _i ∈ range n, (10:ℤ)^41 :=
    sum_le_sum fun i hi => hf i (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul] at he
  have hh : (n:ℤ) ≤ 200 := by exact_mod_cast hn
  rw [digits_pow]
  norm_num
  linarith only [hh,he]

end Tangential.Spectral
