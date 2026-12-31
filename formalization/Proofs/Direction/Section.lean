module
public import Proofs.Direction.Inverse

/-! Section integrals and ordinary derivatives in the two coordinate orders. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def SmoothRapid (f : Field) := ∀ n, Higher Rapid n (fun _ : Unit => f)

def sectionSq (f : Field) := sectionInt (f*f)

variable {f : Field}

namespace SmoothRapid

lemma smooth (h : SmoothRapid f) : ContDiff ℝ ∞ f := (h 0).1 ()

lemma decay (h : SmoothRapid f) : NormalDecay f := NormalDecay.of_higher (h 0)

lemma x (h : SmoothRapid f) : SmoothRapid (dx f) := fun n => (h (n+1)).2.1

lemma y (h : SmoothRapid f) : SmoothRapid (dy f) := fun n => (h (n+1)).2.2

lemma ix (h : SmoothRapid f) (i : ℕ) : SmoothRapid (dx^[i] f) :=
  fun n => (h (n+i)).iter_dx

lemma iy (h : SmoothRapid f) (j : ℕ) : SmoothRapid (dy^[j] f) :=
  fun n => (h (n+j)).iter_dy

lemma line (h : SmoothRapid f) (s : ℝ) : ContDiff ℝ ∞ (fun z => f (s,z)) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma square (h : SmoothRapid f) : SmoothRapid (f*f) :=
  fun n => Higher.mul Rapid.add (fun h1 h2 => h1.growth.mul_rapid h2) (h n) (h n)

lemma integrated (h : SmoothRapid f) : deriv (sectionInt f) = sectionInt (dy f) :=
  funext fun z => (h.decay.integral_dy h.y.decay (h.smooth.differentiable (by simp)) z).deriv

lemma integrated_iter (h : SmoothRapid f) (j : ℕ) :
    iteratedDeriv j (sectionInt f) = sectionInt (dy^[j] f) := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply',(h.iy j).integrated]

lemma integral_smooth (h : SmoothRapid f) : ContDiff ℝ ∞ (sectionInt f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z =>
      (h.decay.integral_dy h.y.decay (h.smooth.differentiable (by simp)) z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,h.integrated]
    exact ⟨fun z => (h.decay.integral_dy h.y.decay (h.smooth.differentiable (by simp))
      z).differentiableAt, by simp, ih h.y⟩

lemma sq_smooth (h : SmoothRapid f) : ContDiff ℝ ∞ (sectionSq f) :=
  h.square.integral_smooth

end SmoothRapid

lemma derivatives_commute (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    mixed f i j = dy^[j] (dx^[i] f) := by
  have aux {g : Field} (h : ContDiff ℝ ∞ g) (k : ℕ) :
      dx (dy^[k] g) = dy^[k] (dx g) ∧ ContDiff ℝ ∞ (dy^[k] g) := by
    induction k with
    | zero => exact ⟨rfl,h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ (dx g),
        commute (c2 ih.2),ih.1]
      exact ⟨rfl,dy_smooth ih.2⟩
  rw [mixed_eq]
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,(aux hf j).1,Function.iterate_succ_apply _ _ f]
    exact ih (dx_smooth hf)

end Tangential.Deformation

