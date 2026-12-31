module
public import Proofs.CrestBox.Dual
public import Proofs.CrestBox.Tree

/-! Every split covers both closed halves, including the rounding point. -/
@[expose] public noncomputable section
namespace Tangential.CrestBox
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Tangential.Crest

lemma midpoint {i j : ℕ} {x : ℝ} (hl : r i ≤ x) (hr : x ≤ r j) :
    r i ≤ r ((i+j)/2) ∧ r ((i+j)/2) ≤ r j := by
  have hh := le.mp (hl.trans hr)
  exact ⟨le.mpr (by omega),le.mpr (by omega)⟩

namespace Inside
variable {p : Point} {q : Box} (h : Inside p q)
include h

lemma split (i : ℕ) : Inside p (q.lower i) ∨ Inside p (q.upper i) := by
  rcases eq_or_ne i 0 with hi|hi
  · rw [Box.lower,Box.upper,ite_eq_left hi,ite_eq_left hi]
    rcases le_total p.x (r ((q.x+q.X)/2)) with ht|ht
    · exact Or.inl { h with xu := ht, xcap := (midpoint h.xl h.xu).2.trans h.xcap }
    exact Or.inr { h with xl := ht }
  rw [Box.lower,Box.upper,ite_eq_right hi,ite_eq_right hi]
  rcases eq_or_ne i 1 with hj|hj
  · rw [ite_eq_left hj,ite_eq_left hj]
    rcases le_total p.a (r ((q.a+q.A)/2)) with ht|ht
    · exact Or.inl { h with au := ht, acap := (midpoint h.aLo h.au).2.trans h.acap }
    exact Or.inr { h with aLo := ht }
  rw [ite_eq_right hj,ite_eq_right hj]
  rcases le_total p.f (r ((q.f+q.F)/2)) with ht|ht
  · exact Or.inl { h with fu := ht }
  exact Or.inr { h with fl := ht }

theorem certified {n i : ℕ} (hc : Box.check n i q = true) : p.R < 0 ∧ 0 < p.D := by
  induction n generalizing i q with
  | zero => exact h.signs hc
  | succ n ih =>
    rw [Box.check,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with hc|⟨hl,hr⟩
    · exact h.signs hc
    rcases h.split i with hh|hh
    · exact ih hh hl
    exact ih hh hr

end Inside
end Tangential.CrestBox
