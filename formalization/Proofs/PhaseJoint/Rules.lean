module
public import Proofs.PhaseJoint.Uniform

/-! Finite sums, products and multipliers for joint families. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

lemma Order.sum {ι : Type*} {t : Finset ι} {F : ι → E → Line}
    (ho : IsOpen U) (h : ∀ i ∈ t, Order U n (F i)) : Order U n (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Param.zero ho n
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Order.scale (h : Order U n f) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p) :
    Order U n (scalar k * f) :=
  (smooth_scalar h.base.opened hk n).mul h

lemma Order.position (h : Order U n f) : Order U n (stretchLine id * f) :=
  ((position_power h.base.opened 0).base n).mul h

namespace Family

lemma congr (h : Family U f) (he : EqOn f g U) : Family U g := fun n => (h n).congr he
lemma zero (ho : IsOpen U) : Family U (0 : E → Line) := depth_zero ho
lemma add (h : Family U f) (k : Family U g) : Family U (f+g) := fun n => (h n).add (k n)
lemma sub (h : Family U f) (k : Family U g) : Family U (f-g) := fun n => (h n).sub (k n)
lemma mul (h : Family U f) (k : Family U g) : Family U (f*g) := fun n => (h n).mul (k n)
lemma scale (h : Family U f) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p) :
    Family U (scalar k * f) := fun n => (h n).scale hk
lemma const_mul (h : Family U f) (r : ℝ) : Family U (r • f) := fun n => (h n).const_mul r
lemma neg (h : Family U f) : Family U (-f) := by rw [← neg_one_smul ℝ f]; exact h.const_mul _
lemma position (h : Family U f) : Family U (stretchLine id * f) :=
  fun n => (position_power h.opened n).times (h n)
lemma upper (h : Family U f) (hu : IsUpper u) : Family U (stretchLine u * f) :=
  fun n => (upper_power h.opened hu n).times (h n)
lemma sum {ι : Type*} {t : Finset ι} {F : ι → E → Line}
    (ho : IsOpen U) (h : ∀ i ∈ t, Family U (F i)) : Family U (∑ i ∈ t, F i) :=
  fun n => depth_sum ho (fun i hi => h i hi n)

end Family
end Tangential.PhaseDecay

