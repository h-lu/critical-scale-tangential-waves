module
public import Proofs.PowerSpace.Advance

/-! Finite power estimates use only the endpoint bounds and the two variational residuals. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

variable {N : ℕ} {X Y : ℕ → M} {S₀ : Submodule ℝ M} {B : ℝ}

structure Chain (m A : Form M) (k d : ℝ) (S₀ : Submodule ℝ M)
    (N : ℕ) (X Y : ℕ → M) (t B : ℝ) : Prop where
  start : Y 0 = X 0
  scalar : ∀ j < N, Y (j+1) ∈ S₀
  full : ∀ j < N, Step m A k (X j) (X (j+1)) ⊤ t
  pure : ∀ j < N, Step m A d (Y (j+1)) (Y j) S₀ t
  top : length A (X N) ≤ B
  bottom : length m (Y N) ≤ B

lemma iterate (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t)
    (f : ℕ → ℝ) (h : ∀ j < N, f j ≤ r*f (j+1)+t) (hb : f N ≤ B) :
    f 0 ≤ r^N * B + N*t := by
  suffices ∀ n, n ≤ N → f 0 ≤ r^n * f n + n*t by
    exact (this N le_rfl).trans (add_le_add_left (mul_le_mul_of_nonneg_left hb (by positivity)) _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hp := mul_le_mul_of_nonneg_left (h n hn) (pow_nonneg hr n)
    refine (ih (Nat.le_of_succ_le hn)).trans ((add_le_add_left hp _).trans ?_)
    push_cast
    rw [pow_succ]
    linarith only [mul_le_of_le_one_left ht (pow_le_one₀ (n:=n) hr hr')]

structure Prepared (m A : Form M) (k d a b r : ℝ) (S₀ : Submodule ℝ M) : Prop where
  mass : Metric m
  energy : Metric A
  dominates : ∀ x, m x x ≤ A x x
  shift : 0 < k
  high : k < a
  positive : 0 < b
  low : b < d
  size : 0 ≤ r
  spaces : ∀ E₀ D₀ : Submodule ℝ M, FiniteDimensional ℝ E₀ → FiniteDimensional ℝ D₀ →
    D₀ ≤ S₀ → ∃ E S L D : Submodule ℝ M, FiniteDimensional ℝ E ∧ E₀ ≤ E ∧ D₀ ≤ S ∧ S ≤ E ∧ S ≤ S₀ ∧
    Split m A a E L ∧ Split m A b S D ∧ Angle m L D r

variable (e : Prepared m A k d a b r S₀) (h : Chain m A k d S₀ N X Y t B)
include h e

lemma forward (p : Split m A a E L) [FiniteDimensional ℝ L]
    (hx : ∀ j ≤ N, X j ∈ E) (ht : 0 ≤ t) :
    length m (e.mass.rest L (X 0)) ≤ (k/a)^N * B + N*t := by
  have h₁ := e.shift.trans e.high
  have h₂ := div_nonneg e.shift.le h₁.le
  refine (mass_le e.dominates _).trans (iterate h₂ ((div_le_one h₁).mpr e.high.le) ht
    (fun j => length A (e.mass.rest L (X j))) ?_ ?_)
  · intro j hj
    exact high_step e.mass e.energy p e.shift.le h₁ ht (hx _ hj.le) (hx _ hj)
      (fun v _ => h.full j hj v Submodule.mem_top)
  refine le_trans (sqrt_le_sqrt ?_) h.top
  rw [p.energy e.mass e.energy (hx N le_rfl)]
  exact le_add_of_nonneg_left (e.energy.nonneg _)

lemma backward (q : Split m A b S D) [FiniteDimensional ℝ D]
    (hy : ∀ j < N, Y (j+1) ∈ S) (hs : S ≤ S₀) (ht : 0 ≤ t) :
    length m (e.mass.project D (X 0)) ≤ (b/d)^N * B + N*(t*√b/d) := by
  have hd := e.positive.trans e.low
  rw [← h.start]
  refine iterate (div_nonneg e.positive.le hd.le) ((div_le_one hd).mpr e.low.le)
    (by positivity) (fun j => length m (e.mass.project D (Y j))) (fun j hj => ?_)
    ((e.mass.contract _ _).trans h.bottom)
  exact low_step e.mass e.energy q hd e.positive ht (hy _ hj)
    (fun v hv => h.pure j hj v (hs hv))

end Tangential.PowerSpace
