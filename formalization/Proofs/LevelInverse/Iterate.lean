module
public import Proofs.LevelInverse.Solve

/-! Once consecutive mass norms of the symmetric iterates increase, they keep increasing. -/
@[expose] public noncomputable section
namespace Tangential.LevelInverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d t : ℝ} {R u f : Field} {v : Jet} {x y : graph g.Ω}
  {n N : ℕ}

variable {b : Setup g h R} {S : Wall.System g h u}
namespace Inverse
variable (r : Inverse b S k d)

def iter : ℕ → graph g.Ω →L[ℝ] graph g.Ω
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => r.map.comp (iter n)

lemma start (x : graph g.Ω) : r.iter 0 x = x := rfl

lemma step (x : graph g.Ω) (n : ℕ) : r.iter (n+1) x = r.map (r.iter n x) := rfl

def size (x : graph g.Ω) (n : ℕ) := ‖J g.Ω (r.iter n x)‖

lemma convex (x : graph g.Ω) (n : ℕ) :
    r.size x (n+1)^2 ≤ r.size x n * r.size x (n+2) := by
  unfold size
  rw [← real_inner_self_eq_norm_sq,r.step x (n+1),r.step x n,r.symm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm ..)

lemma grow (ht : r.size x n < r.size x (n+1)) : r.size x (n+1) < r.size x (n+2) := by
  have hh : 0 ≤ r.size x n := norm_nonneg _
  have hf := mul_lt_mul_of_pos_right ht (hh.trans_lt ht)
  rw [← sq] at hf
  exact lt_of_mul_lt_mul_left (hf.trans_le (r.convex x n)) hh

lemma rise (ht : r.size x 0 < r.size x (n+1)) : r.size x n < r.size x (n+1) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rcases lt_or_ge (r.size x 0) (r.size x (n+1)) with h|h
    · exact r.grow (ih h)
    exact h.trans_lt ht

lemma bounded (hN : r.size x N ≤ r.size x 0) (hn : n ≤ N) : r.size x n ≤ r.size x 0 := by
  induction N with
  | zero => rw [Nat.eq_zero_of_le_zero hn]
  | succ N ih =>
    rcases hn.eq_or_lt with h|h
    · exact h.symm ▸ hN
    apply ih _ (Nat.le_of_lt_succ h)
    by_contra! ht
    cases N with
    | zero => exact (lt_irrefl _ ht)
    | succ N => exact hN.not_gt (ht.trans (r.grow (r.rise ht)))

lemma domain (x : graph g.Ω) (n : ℕ) : r.iter (n+1) x ∈ space b :=
  (r.solves (r.iter n x)).1

lemma smooth_iter (hx : Rep x (jet f)) (hf : ContDiffOn ℝ ∞ f g.Ω) (n : ℕ) :
    ∃ q, TubeMoment.Scalar g.ell q ∧ Rep (r.iter (n+1) x) (jet (lift g h R q)) := by
  induction n with
  | zero => exact r.smooth hx hf
  | succ n ih =>
    obtain ⟨q,hq,hy⟩ := ih
    exact r.smooth hy ((hq.test (TubeLap.base b)).physical b).1.contDiffOn

end Inverse

end Tangential.LevelInverse
