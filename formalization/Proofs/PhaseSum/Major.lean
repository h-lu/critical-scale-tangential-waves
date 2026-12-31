module
public import Proofs.PhaseSum.Finite

/-! Summable estimates uniform in the length of the locally finite sum. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {σ : E → ℝ} {F : ℕ → E → ℝ} {x : E}
  {ζ v : Line} {ε : ℕ → ℝ} {i j k m n : ℕ} {δ a C r t : ℝ}

variable {V : ℕ → Line}

lemma Limit.lower (hl : Limit U σ F i k r v C) (ha : a ≤ r) :
    Limit U σ F i k a v C := by
  intro t x hx
  refine le_trans ?_ (hl t x hx)
  gcongr

def Major (U : Set E) (σ : E → ℝ) (F : ℕ → E → ℝ) (V : ℕ → Line)
    (k : ℕ) (a : ℝ) :=
  ∃ B : ℕ → ℝ, Summable B ∧ (∀ i, 0 ≤ B i) ∧ ∀ i, Limit U σ F i k a (V i) (B i)

lemma major (hf : Coefficients U σ F) (ha : 0 < a)
    (hb : ∀ i, ∃ D : ℝ, 0 < D ∧ ∀ t, |V i t| ≤ D)
    (hc : ∀ᶠ i in atTop, Limit U σ F i k a (V i) (budget i)) :
    Major U σ F V k a := by
  choose D hd hh using hb
  choose B hB hF using fun i => hf.bound i k a ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let G := fun i => if i < N then D i * B i else (0:ℝ)
  have hg : Summable G := summable_of_ne_finset_zero (s:=Finset.range N)
    fun i hi => ite_eq_right (by simpa using hi)
  have hn (i) : 0 ≤ G i := by
    dsimp only [G]
    split
    · exact (mul_pos (hd _) (hB _)).le
    exact le_rfl
  refine ⟨G+budget,hg.add budget_sum,fun i => add_nonneg (hn i) (budget_pos i).le,
    fun i t x hx => ?_⟩
  rw [Pi.add_apply]
  rcases lt_or_ge i N with hi|hi
  · refine le_add_of_le_of_nonneg ?_ (budget_pos i).le
    rw [show G i = D i * B i from ite_eq_left hi]
    exact mul_le_mul (hh _ _) (hF i x hx) (by positivity) (hd i).le
  exact le_add_of_nonneg_of_le (hn i) (hN i hi t x hx)

namespace Ready
variable (h : Ready U σ F ζ ε)
include h

lemma tails (m k : ℕ) (ha : 0 < a) :
    Major U σ F (piece ζ ε m) k a := by
  apply major h.toCoefficients ha
  · intro i
    rw [piece]
    split
    · obtain ⟨D,hD,hb⟩ := scaled_bounds h.radii.cut (i-m)
      exact ⟨_,mul_pos (pow_pos (h.radii.pos i) _) hD,fun t => (hb _ (h.radii.pos i) t).1⟩
    exact ⟨1,one_pos,by simp⟩
  obtain ⟨n,hn⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop m,eventually_ge_atTop n]
    with i hi hm hn'
  have ha' : a ≤ (i:ℝ)+1 :=
    le_trans hn.le ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))
  rw [piece,ite_eq_left hm.le]
  exact ((h.cost i k hi (i-m) (Nat.sub_le ..)).1 (Nat.sub_pos_of_lt hm)).lower ha'

lemma derivatives (k : ℕ) (ha : 0 < a) :
    Major U σ F (fun i => deriv (piece ζ ε 0 i)) k a := by
  apply major h.toCoefficients ha
  · intro i
    obtain ⟨D,hD,hb⟩ := scaled_bounds h.radii.cut i
    rw [piece_zero]
    have hd := h.radii.pos i
    exact ⟨_,mul_pos (mul_pos (pow_pos hd _) (inv_pos.mpr hd)) hD,fun t => (hb _ hd t).2⟩
  obtain ⟨n,hn⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 1,eventually_ge_atTop n]
    with i hi hm hn'
  have ha' : a ≤ (i:ℝ)+1 :=
    le_trans hn.le ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))
  rw [piece_zero]
  exact ((h.cost i k hi i le_rfl).2 hm).lower ha'

end Ready

end Tangential.PhaseSum
