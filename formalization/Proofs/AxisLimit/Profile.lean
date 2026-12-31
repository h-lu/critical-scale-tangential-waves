module
public import Proofs.AxisLimit.Difference

/-! A separated limiting profile determines the limiting direction and its tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

variable {g R : ℕ → Field} {φ p : Line} {ν : ℝ}

theorem separated (h : Mode φ) (hg : ∀ n, SmoothRapid (g n))
    (hf : ∀ n, Frame (g n) (R n)) (ht : Higher (Tilted ν) 3 g)
    (hp : ContDiff ℝ ∞ p) (ha : p 0 ≠ 0 ∨ deriv p 0 ≠ 0)
    (hl : ∀ s z, Tendsto (fun n => g n (s,z)) atTop (𝓝 (p z*φ s))) :
    Limits R φ := by
  have h1 := derive ht.1 (hp.differentiable (by simp)) hl
  have h2 := derive ht.2.2 ((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)) h1
  exact simple (d:=deriv (deriv p) 0) h hg hf (near ht.1.1 (fun s => hl s 0))
    (near ht.2.2.1 (fun s => h1 s 0)) (near ht.2.2.2.2 (fun s => h2 s 0)) ha

theorem profile (h : Mode φ) (hg : ∀ n, SmoothRapid (dy (g n)))
    (hf : ∀ n, Frame (dy (g n)) (R n)) (ht : Higher (Tilted ν) 4 g)
    (hp : ContDiff ℝ ∞ p) (ha : deriv p 0 ≠ 0 ∨ deriv (deriv p) 0 ≠ 0)
    (hl : ∀ s z, Tendsto (fun n => g n (s,z)) atTop (𝓝 (p z*φ s))) :
    Limits R φ :=
  separated h hg hf ht.2.2 (contDiff_infty_iff_deriv.mp hp).2 ha
    (derive ht.1.1 (hp.differentiable (by simp)) hl)

lemma at_shift {R : Field} (hd : Differentiable ℝ R) (φ : Line) (z : ℝ) :
    size (shift R z - liftLine φ) 0 = size (R - liftLine φ) z ∧
    size (dy (shift R z)) 0 = size (dy R) z := by
  rw [dy_shift hd]
  simp only [size,sectionSq,sectionInt,Pi.mul_apply,Pi.sub_apply,shift,liftLine,zero_add]
  exact ⟨trivial,trivial⟩

end Tangential.AxisLimit

