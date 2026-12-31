module
public import Proofs.PhaseDecay.Reconstruct

/-! Finite normal derivative estimates and the algebra used in the normal equation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

def Stage (U : Set E) (P : Set E → (E → Line) → Prop) : ℕ → (E → Line) → Prop
  | 0, f => P U f
  | n+1, f => Stage U P n f ∧ Normal U f (dn f) ∧ Stage U P n (dn f)

abbrev Depth (U : Set E) := Stage U Param
abbrev Power (U : Set E) := Stage U Mult

def Family (U : Set E) (f : E → Line) := ∀ n, Depth U n f

variable {R : Set E → (E → Line) → Prop}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Stage.base (h : Stage U R n f) : R U f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Stage.lower (h : Stage U R (n+1) f) : Stage U R n f := h.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Stage.d (h : Stage U R (n+1) f) : Stage U R n (dn f) := h.2.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Stage.der (h : Stage U R (n+1) f) : Normal U f (dn f) := h.2.1

lemma Stage.congr (h : Depth U n f) (he : EqOn f g U) : Depth U n g := by
  induction n generalizing f g with
  | zero => exact h.base.congr he
  | succ n ih =>
    refine ⟨ih h.lower he,fun p hp => ?_,ih h.d (fun p hp => congrArg deriv (he hp))⟩
    rw [dn,← he hp]
    exact h.der p hp

lemma up {w : E → Line} (h : Depth U n f) (hd : Normal U f w) (hw : Depth U n w) :
    Depth U (n+1) f :=
  ⟨h,fun p hp s => (hd.unique hp) ▸ hd p hp s,hw.congr hd.unique⟩

lemma Stage.next [FiniteDimensional ℝ E] (h : Depth U n f) (v : E) : Depth U n (step v f) := by
  induction n generalizing f with
  | zero => exact h.base.next v
  | succ n ih => exact up (ih h.lower) (h.der.next h.base h.d.base v) (ih h.d)

lemma Stage.add (h : Depth U n f) (k : Depth U n g) : Depth U n (f+g) := by
  induction n generalizing f g with
  | zero => exact h.base.add k.base
  | succ n ih =>
    exact up (ih h.lower k.lower) (fun p hp s => (h.der p hp s).add (k.der p hp s))
      (ih h.d k.d)

lemma Stage.sub (h : Depth U n f) (k : Depth U n g) : Depth U n (f-g) := by
  induction n generalizing f g with
  | zero => exact h.base.sub k.base
  | succ n ih =>
    exact up (ih h.lower k.lower) (fun p hp s => (h.der p hp s).sub (k.der p hp s))
      (ih h.d k.d)

lemma Stage.power (h : Depth U n f) : Power U n f := by
  induction n generalizing f with
  | zero => exact h.base.factor
  | succ n ih => exact ⟨ih h.lower,h.der,ih h.d⟩

lemma Stage.times (h : Power U n f) (k : Depth U n g) : Depth U n (f*g) := by
  induction n generalizing f g with
  | zero => exact h.base.mul k.base
  | succ n ih =>
    exact up (ih h.lower k.lower) (fun p hp s => (h.der p hp s).mul (k.der p hp s))
      ((ih h.d k.lower).add (ih h.lower k.d))

lemma Stage.mul (h : Depth U n f) (k : Depth U n g) : Depth U n (f*g) :=
  h.power.times k

lemma depth_zero (ho : IsOpen U) (n : ℕ) : Depth U n (0 : E → Line) := by
  induction n with
  | zero => exact Param.zero ho
  | succ n ih => exact up ih (fun _ _ s => hasDerivAt_const s (0:ℝ)) ih

lemma Stage.scale (h : Depth U n f) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p) :
    Depth U n (scalar k*f) := by
  induction n generalizing f with
  | zero => exact h.base.scale hk
  | succ n ih =>
    exact up (ih h.lower) (fun p hp s => (h.der p hp s).const_mul (k p)) (ih h.d)

lemma Stage.const_mul (h : Depth U n f) (r : ℝ) : Depth U n (r • f) :=
  h.scale (k:=fun _ => r) fun _ _ => contDiffAt_const

lemma depth_sum {ι : Type*} {t : Finset ι} {F : ι → E → Line}
    (ho : IsOpen U) (h : ∀ i ∈ t, Depth U n (F i)) : Depth U n (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact depth_zero ho n
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Tangential.PhaseDecay
