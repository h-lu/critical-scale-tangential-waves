module
public import Proofs.PowerPure.Step

/-! A common scale and a common budget for both directions of the finite comparison. -/
@[expose] public noncomputable section
namespace Tangential.PowerMatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerWindow PowerSpace PowerForm

variable {g : Geometry} {c : Cells} {T B C M D₀ : ℝ} {e : Focus g c}
  {q : Line} {n N l : ℕ}


def allowance (e : Focus g c) (M B C : ℝ) :=
  max (e.C+1+PowerFull.rate e.ρ M) (max (2*PowerPure.cost e.ρ M B C e.d) (1+B))

lemma top (e : Focus g c) (M B C : ℝ) :
    e.C+1+PowerFull.rate e.ρ M ≤ allowance e M B C := le_max_left _ _

lemma bottom (e : Focus g c) (M B C : ℝ) :
    1+B ≤ allowance e M B C := (le_max_right _ _).trans (le_max_right _ _)

lemma positive (e : Focus g c) (M C : ℝ) (hB : 0 < B) :
    0 < allowance e M B C := lt_of_lt_of_le (by positivity) (bottom e M B C)

lemma increase {k a b : ℝ} {A : Form PowerForm.D} {x y : PowerForm.D}
    {S : Submodule ℝ PowerForm.D} (hs : Step mass A k x y S a) (hle : a ≤ b) :
    Step mass A k x y S b := fun v hv =>
  (hs v hv).trans (mul_le_mul_of_nonneg_right hle (length_nonneg ..))

lemma chain (P : Wall.Layer.Patch g) (hT : 1 ≤ T) (hM : 0 < M) (hB : 0 < B) (hC : 0 < C)
    (hq : Guard e.ρ T M q) (h : PowerAxis.Accuracy e T B C n)
    (hr : PowerFull.Row P e T D₀ n N) :
    Chain mass (PowerRank.model e).A (e.C+1) e.d (scalar e.R) N
      (PowerFull.X P e hq n) (PowerPure.Y P e hq n) (allowance e M B C*D₀/T)
      (allowance e M B C*D₀) := by
  have ht := zero_lt_one.trans_le hT
  have hd := PowerNorm.Bound.pos (hr.full 0 (Nat.zero_le _))
  refine ⟨rfl,fun j _ => PowerPure.scalar P hq n j,?_,?_,?_,?_⟩
  · intro j hj
    refine increase (PowerFull.step P e ht hM hq hr.inc hr.near
      (hr.full j (by omega)) (hr.full (j+1) (by omega))) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (PowerRank.model e).shift.le).trans (top e M B C)) hd) ht.le
  · intro j hj
    refine increase (PowerPure.step P ht hM hB hC hq h hr hj) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hd) ht.le
  · exact (PowerFull.terminal P e hT hM hq hr.inc hr.near (hr.full N (by omega))
      (hr.full (N+1) le_rfl)).trans (mul_le_mul_of_nonneg_right (top e M B C) hd)
  · exact (PowerPure.endpoint P hB hq h.limited hr).trans
      (mul_le_mul_of_nonneg_right (bottom e M B C) hd)

end Tangential.PowerMatch
