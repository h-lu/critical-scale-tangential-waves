module
public import Proofs.GapForm.Extend

/-! Converting one-based level inequalities into strict counts and exact classical multiplicity. -/
@[expose] public noncomputable section
namespace Tangential.GapForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {D : Jet → Prop} {m q p : Jet → ℝ} {φ v : Jet} {e γ : ℝ} {j : ℕ}


variable {l : ℕ → ℝ} {mode : ℝ → Field → Prop}

structure Band (l : ℕ → ℝ) (n : ℕ) (γ e : ℝ) : Prop where
  index : 1 ≤ n
  small : 4*e < γ
  left : ∀ i, 1 ≤ i → i < 2*n → l i < -(2*γ)
  center : |l (2*n)| ≤ e
  right : ∀ i, 2*n < i → 2*γ < l i

lemma count (ho : Ordered D m q mode l) {a : ℝ}
    (he : {i | 1 ≤ i ∧ l i < a} = Ico 1 (j+1)) :
    Count ℝ (Below D m q a) j := by
  obtain ⟨k,⟨_,h⟩,ht⟩ := ho.2.2.2.1 a
  rw [he] at h
  have hj : (Ico 1 (j+1) : Set ℕ).ncard = j := by
    rw [Set.ncard_eq_toFinset_card _ (finite_Ico ..)]
    simp
  rw [hj] at h
  exact h.symm ▸ ht

namespace Band
variable (B : Band l n γ e)
include B

lemma nonneg : 0 ≤ e := (abs_nonneg _).trans B.center
lemma pos : 0 < γ := by linarith [B.nonneg,B.small]
lemma near : |l (2*n)| < γ := B.center.trans_lt (by linarith [B.nonneg,B.small])
lemma unique (hi : 1 ≤ j) (hl : |l j| ≤ 2*γ) : j = 2*n := by
  rcases lt_trichotomy j (2*n) with h|h|h
  · exact ((B.left _ hi h).not_ge (abs_le.mp hl).1).elim
  · exact h
  exact ((B.right _ h).not_ge (abs_le.mp hl).2).elim

lemma negative (ho : Ordered D m q mode l) (ha : -(2*γ) ≤ a) (hb : a ≤ -γ) :
    Count ℝ (Below D m q a) (2*n-1) := by
  apply count ho
  rw [show 2*n-1+1 = 2*n by have := B.index; omega]
  ext i
  constructor
  · rintro ⟨hi,hl⟩
    refine ⟨hi,lt_of_not_ge fun h => ?_⟩
    have hm := ho.1 (show 2*n ∈ Ici 1 by have := B.index; change 1 ≤ 2*n; omega) hi h
    linarith only [(abs_lt.mp B.near).1,hm,hb,hl]
  exact fun hi => ⟨hi.1,(B.left i hi.1 hi.2).trans_le ha⟩

lemma positive (ho : Ordered D m q mode l) :
    Count ℝ (Below D m q (2*γ)) (2*n) := by
  apply count ho
  ext i
  constructor
  · rintro ⟨hi,hl⟩
    exact ⟨hi,by by_contra! h; exact hl.not_ge (B.right i (by omega)).le⟩
  intro hi
  have hx : i ≤ 2*n := Nat.le_of_lt_succ hi.2
  have hm := ho.1 hi.1 (hi.1.trans hx) hx
  exact ⟨hi.1,hm.trans_lt (by linarith only [(abs_lt.mp B.near).2,B.pos])⟩

lemma simple (ho : Ordered D m q mode l) :
    Count ℝ (mode (l (2*n))) 1 := by
  obtain ⟨j,⟨_,h⟩,ht⟩ := ho.2.2.2.2 (l (2*n))
  have he : {i | 1 ≤ i ∧ l i = l (2*n)} = {2*n} := by
    ext i
    refine ⟨fun ⟨hi,hl⟩ => B.unique hi ?_,?_⟩
    · rw [hl]
      linarith only [B.near,B.pos]
    rintro rfl
    exact ⟨by have := B.index; omega,rfl⟩
  rw [he,ncard_singleton] at h
  exact h.symm ▸ ht

lemma unrestricted (ho : Ordered D m q mode (level D m q))
    (H : l = level D m q) : UnrestrictedGap D m q mode n γ e := by
  subst l
  exact ⟨ho,B.negative ho (by linarith [B.pos]) le_rfl,B.center,B.near.le,B.simple ho,
    fun _ hi hh => B.unique hi (by linarith only [B.pos,hh])⟩

lemma compression (ho : Ordered D m q mode l) (H : Test D m q p φ e) :
    CompressionGap D m q (fun v => p v = 0) n γ :=
  H.compress B.small B.index (B.negative ho le_rfl (by linarith [B.pos])).1
    (by simpa only [show 2*n-1+1 = 2*n by have := B.index; omega] using
      (B.negative ho (by linarith [B.pos]) le_rfl).2) (B.positive ho).2

end Band

end Tangential.GapForm
