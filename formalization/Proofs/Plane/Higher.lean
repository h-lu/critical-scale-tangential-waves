module
public import Proofs.Plane.Rates

/-! Uniform control of all words in the coordinate derivatives. -/
@[expose] public noncomputable section
namespace Tangential.Rates
open scoped ContDiff

variable {ι : Type*} {P Q : (ι → Field) → Prop}
variable {n : ℕ} {F G : ι → Field}

def Higher (P : (ι → Field) → Prop) : ℕ → (ι → Field) → Prop
  | 0,F => (∀ i, ContDiff ℝ ∞ (F i)) ∧ P F
  | n+1,F => Higher P n F ∧ Higher P n (fun i => dx (F i)) ∧ Higher P n (fun i => dy (F i))

namespace Higher

lemma base (h : Higher P n F) : (∀ i, ContDiff ℝ ∞ (F i)) ∧ P F := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma diff (h : Higher P n F) (i) : Differentiable ℝ (F i) :=
  (h.base.1 i).differentiable (by simp)

lemma add (plus : ∀ {f g}, P f → P g → P (f+g))
    (h : Higher P n F) (k : Higher P n G) : Higher P n (F+G) := by
  induction n generalizing F G with
  | zero => exact ⟨fun i => (h.1 i).add (k.1 i),plus h.2 k.2⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,?_,?_⟩
    · simp only [Pi.add_apply,dx_add (h.diff _) (k.diff _)]
      exact ih h.2.1 k.2.1
    · simp only [Pi.add_apply,dy_add (h.diff _) (k.diff _)]
      exact ih h.2.2 k.2.2

lemma sub (minus : ∀ {f g}, P f → P g → P (f-g))
    (h : Higher P n F) (k : Higher P n G) : Higher P n (F-G) := by
  induction n generalizing F G with
  | zero => exact ⟨fun i => (h.1 i).sub (k.1 i),minus h.2 k.2⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,?_,?_⟩
    · simp only [Pi.sub_apply,dx_sub (h.diff _) (k.diff _)]
      exact ih h.2.1 k.2.1
    · simp only [Pi.sub_apply,dy_sub (h.diff _) (k.diff _)]
      exact ih h.2.2 k.2.2

lemma mul (plus : ∀ {f g}, P f → P g → P (f+g)) (times : ∀ {f g}, Q f → P g → P (f*g))
    (h : Higher Q n F) (k : Higher P n G) : Higher P n (F*G) := by
  induction n generalizing F G with
  | zero => exact ⟨fun i => (h.1 i).mul (k.1 i),times h.2 k.2⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,?_,?_⟩
    · simp only [Pi.mul_apply,dx_mul (h.diff _) (k.diff _)]
      exact add plus (ih h.2.1 k.1) (ih h.1 k.2.1)
    · simp only [Pi.mul_apply,dy_mul (h.diff _) (k.diff _)]
      exact add plus (ih h.2.2 k.1) (ih h.1 k.2.2)

lemma map (hm : ∀ f, P f → Q f) (h : Higher P n F) : Higher Q n F := by
  induction n generalizing F with
  | zero => exact ⟨h.1,hm _ h.2⟩
  | succ n ih => exact ⟨ih h.1,ih h.2.1,ih h.2.2⟩

lemma next (grad : ∀ {f : ι → Field}, P f → P (fun i => lap (f i)) →
      (∀ i, ContDiff ℝ ∞ (f i)) → P (fun i => dx (f i)) ∧ P (fun i => dy (f i)))
    (h : Higher P n F) (k : Higher P n (fun i => lap (F i))) : Higher P (n+1) F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨hx,hy⟩ := grad h.2 k.2 h.1
    exact ⟨h,⟨fun i => dx_smooth (h.1 i),hx⟩,⟨fun i => dy_smooth (h.1 i),hy⟩⟩
  | succ n ih =>
    refine ⟨h,ih h.2.1 ?_,ih h.2.2 ?_⟩
    · simp only [lap_dx (h.base.1 _)]
      exact k.2.1
    · simp only [lap_dy (h.base.1 _)]
      exact k.2.2

lemma iter_dx {m : ℕ} (h : Higher P (n+m) F) :
    Higher P n (fun i => dx^[m] (F i)) := by
  induction m generalizing F with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ] at h
    simp only [Function.iterate_succ_apply]
    exact ih h.2.1

lemma iter_dy {m : ℕ} (h : Higher P (n+m) F) :
    Higher P n (fun i => dy^[m] (F i)) := by
  induction m generalizing F with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ] at h
    simp only [Function.iterate_succ_apply]
    exact ih h.2.2

lemma mixed {i j : ℕ} (h : Higher P (i+j) F) : P (fun a => Tangential.mixed (F a) i j) := by
  have h1 : Higher P (0+i) (fun a => dy^[j] (F a)) := by simpa using h.iter_dy
  simp only [mixed_eq]
  exact h1.iter_dx.base.2

end Higher
end Tangential.Rates

