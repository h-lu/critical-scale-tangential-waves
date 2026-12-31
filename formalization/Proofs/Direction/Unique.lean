module
public import Proofs.Direction.Charts

/-! Uniqueness and translation covariance of the positive normalized direction. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {f R U : Field} {T : ℝ}

lemma Frame.unique (h : Frame f R) (k : Frame f U) : R = U := by
  funext ⟨s,z⟩
  have compare {g : Field} {a b : ℝ} (ha : a ≠ 0)
      (e : ∀ s, g (s,z) = a * R (s,z)) (d : ∀ s, g (s,z) = b * U (s,z)) :
      R (s,z) = U (s,z) := by
    have hab := (h.length e).symm.trans (k.length d)
    have h1 := congrArg (fun t : ℝ => t ^ 2) ((e s).symm.trans (d s))
    simp only [mul_pow,← hab] at h1
    exact (sq_eq_sq₀ (h.pos _).le (k.pos _).le).mp
      (mul_left_cancel₀ (pow_ne_zero 2 ha) h1)
  obtain ⟨a,ea,ea'⟩ := h.aligned z
  obtain ⟨b,eb,eb'⟩ := k.aligned z
  by_cases ha : a = 0
  · have hb : b = 0 := (mul_eq_zero.mp ((eb 0).symm.trans
      ((ea 0).trans (by rw [ha,zero_mul])))).resolve_right (k.pos _).ne'
    obtain ⟨a',ha',ea'⟩ := ea' ha
    obtain ⟨b',_,eb'⟩ := eb' hb
    exact compare ha' ea' eb'
  exact compare ha ea eb

lemma Frame.shift (h : Frame f R) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    Frame (Tangential.shift f a) (Tangential.shift R a) where
  pos _ := h.pos _
  unit z := h.unit (z+a)
  aligned z := by
    unfold Aligned
    rw [dy_shift (hf.differentiable (by simp))]
    exact h.aligned (z+a)

lemma Frame.period (h : Frame f R) (hf : ContDiff ℝ ∞ f) (hp : Period f T) : Period R T :=
  (show Frame f (Tangential.shift R T) by
    simpa only [show Tangential.shift f T = f from hp] using h.shift hf T).unique h

lemma mixed_shift (hf : ContDiff ℝ ∞ f) (a : ℝ) (i j : ℕ) :
    mixed (shift f a) i j = shift (mixed f i j) a := by
  have h1 (g : Field) (i : ℕ) : dx^[i] (shift g a) = shift (dx^[i] g) a := by
    induction i generalizing g with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply,dx_shift,ih,Function.iterate_succ_apply _ i]
  rw [mixed_eq,mixed_eq]
  induction j generalizing f with
  | zero => exact h1 f i
  | succ j ih =>
    rw [Function.iterate_succ_apply,dy_shift (hf.differentiable (by simp)),
      Function.iterate_succ_apply _ _ f]
    exact ih (dy_smooth hf)

lemma mixed_period (hf : ContDiff ℝ ∞ f) (hp : Period f T) (i j : ℕ) :
    Period (mixed f i j) T := by
  unfold Period at hp ⊢
  rw [← mixed_shift hf,hp]

lemma DecayOn.shift (h : DecayOn univ f) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    DecayOn univ (Tangential.shift f a) := by
  intro i j
  obtain ⟨C,hC,b⟩ := h i j
  exact ⟨C,hC,fun s z _ => by rw [mixed_shift hf]; exact b s (z+a) (mem_univ _)⟩

end Tangential.Deformation

