module
public import Proofs.PhaseDecay.Evaluation

/-! Products and differences with a factor of at most exponential growth in the normal variable. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ}

def Slow (U : Set E) (f : E → Line) :=
  ∀ p ∈ U, ∃ r : ℝ, 0 ≤ r ∧ ∃ B : ℝ, 0 < B ∧
    ∀ᶠ y in 𝓝 p, ∀ s, |f y s| ≤ B * exp (r*|s|)

section
omit [NormedSpace ℝ E]

lemma Fast.slow (h : Fast U f) : Slow U f := by
  intro p hp
  obtain ⟨B,hB,hh⟩ := h p hp 1 one_pos
  refine ⟨0,le_rfl,B,hB,?_⟩
  filter_upwards [hh] with y hy s
  exact (hy s).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hB.le)

lemma Fast.add (h : Fast U f) (k : Fast U g) : Fast U (f+g) := by
  intro p hp a ha
  obtain ⟨B,hB,hh⟩ := h p hp a ha
  obtain ⟨C,hC,hk⟩ := k p hp a ha
  refine ⟨B+C,add_pos hB hC,?_⟩
  filter_upwards [hh,hk] with y hy hz s
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hy s) (hz s))

lemma Slow.mul (h : Slow U f) (k : Fast U g) : Fast U (f*g) := by
  intro p hp a ha
  obtain ⟨r,hr,B,hB,hh⟩ := h p hp
  obtain ⟨C,hC,hk⟩ := k p hp (a+r) (by positivity)
  refine ⟨B*C,mul_pos hB hC,?_⟩
  filter_upwards [hh,hk] with y hy hz s
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  exact (mul_le_mul (hy s) (hz s) (abs_nonneg _) (by positivity)).trans_eq (by
    rw [mul_mul_mul_comm,← exp_add,show r*|s| + -(a+r)*|s| = -a*|s| by ring])

end

structure Factor (U : Set E) (f : E → Line) : Prop where
  opened : IsOpen U
  smooth : ∀ p ∈ U, ∀ s, ContDiffAt ℝ ∞ (fun y => f y s) p
  joint : ContinuousOn (Function.uncurry f) (U ×ˢ univ)
  slow : Slow U f

def Factors (U : Set E) : ℕ → (E → Line) → Prop
  | 0, f => Factor U f
  | n+1, f => Factors U n f ∧ ∀ v, Factors U n (step v f)

def Mult (U : Set E) (f : E → Line) : Prop := ∀ n, Factors U n f

lemma Factors.base (h : Factors U n f) : Factor U f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma Order.factor (h : Order U n f) : Factors U n f := by
  induction n generalizing f with
  | zero => exact ⟨h.base.opened,h.base.smooth,h.base.joint,h.base.fast.slow⟩
  | succ n ih => exact ⟨ih h.1,fun v => ih (h.2 v)⟩

lemma Order.add (h : Order U n f) (k : Order U n g) : Order U n (f+g) := by
  induction n generalizing f g with
  | zero =>
    exact ⟨h.base.opened,fun p hp s => (h.base.smooth p hp s).add (k.base.smooth p hp s),
      h.base.joint.add k.base.joint,h.base.fast.add k.base.fast⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun v => (ih (h.2 v) (k.2 v)).congr ?_⟩
    intro p hp
    funext s
    simp only [step,Pi.add_apply,fderiv_fun_add (h.base.diff hp s) (k.base.diff hp s),
      add_apply]

lemma Factors.mul (h : Factors U n f) (k : Order U n g) : Order U n (f*g) := by
  induction n generalizing f g with
  | zero =>
    exact ⟨h.base.opened,fun p hp s => (h.base.smooth p hp s).mul (k.base.smooth p hp s),
      h.base.joint.mul k.base.joint,h.base.slow.mul k.base.fast⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun v =>
      ((ih h.1 (k.2 v)).add (ih (h.2 v) k.1)).congr ?_⟩
    intro p hp
    funext s
    have hd := (h.base.smooth p hp s).differentiableAt (by simp)
    simp only [step,Pi.mul_apply,Pi.add_apply,fderiv_fun_mul hd (k.base.diff hp s),
      add_apply,smul_apply,smul_eq_mul]
    ring

lemma Param.factor (h : Param U f) : Mult U f := fun n => (h n).factor
lemma Param.add (h : Param U f) (k : Param U g) : Param U (f+g) := fun n => (h n).add (k n)
lemma Mult.mul (h : Mult U f) (k : Param U g) : Param U (f*g) := fun n => (h n).mul (k n)
lemma Param.mul (h : Param U f) (k : Param U g) : Param U (f*g) := h.factor.mul k

end Tangential.PhaseDecay
