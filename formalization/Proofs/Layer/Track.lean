module
public import Proofs.Layer.Derivative

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {ι : Type*}
abbrev Lines (ι : Type*) := ι → ℝ → Line

namespace Model
variable (b : Model ι)

def D (F : Lines ι) : Lines ι := fun i r => b.h i • deriv (F i r)

def Control (R : ℝ) (F : Lines ι) :=
  (∀ i r, ContDiff ℝ ∞ (F i r)) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, b.h i = t →
      ∀ r : ℝ, |r| < R → ∀ y, |F i r y| ≤ M

def Track (R : ℝ) : ℕ → Lines ι → Prop
  | 0, F => b.Control R F
  | n+1, F => Track R n F ∧ Track R n (b.D F)

variable {b} {R : ℝ} {F G : Lines ι} {n : ℕ}

lemma Track.base (h : b.Track R n F) : b.Control R F := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma Track.diff (h : b.Track R n F) (i : ι) (r y : ℝ) : DifferentiableAt ℝ (F i r) y :=
  h.base.1 i r |>.differentiable (by simp) y

lemma Track.add (h : b.Track R n F) (k : b.Track R n G) : b.Track R n (F+G) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨M,hM,hu⟩ := h.2
    obtain ⟨N,hN,hv⟩ := k.2
    refine ⟨fun i r => (h.1 _ _).add (k.1 _ _),M+N,add_pos hM hN,?_⟩
    filter_upwards [hu,hv] with t hf hg i hi r hr y
    exact (abs_add_le ..).trans (add_le_add (hf i hi r hr y) (hg i hi r hr y))
  | succ n ih =>
    have he : b.D (F+G) = b.D F + b.D G := by
      funext i r y
      simp only [D,Pi.add_apply,Pi.smul_apply,deriv_add (h.diff i r y) (k.diff i r y),smul_add]
    exact ⟨ih h.1 k.1,he.symm ▸ ih h.2 k.2⟩

lemma Track.mul (h : b.Track R n F) (k : b.Track R n G) : b.Track R n (F*G) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨M,hM,hu⟩ := h.2
    obtain ⟨N,hN,hv⟩ := k.2
    refine ⟨fun i r => (h.1 _ _).mul (k.1 _ _),M*N,mul_pos hM hN,?_⟩
    filter_upwards [hu,hv] with t hf hg i hi r hr y
    simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hf i hi r hr y) (hg i hi r hr y) (abs_nonneg _) hM.le
  | succ n ih =>
    have he : b.D (F*G) = b.D F * G + F * b.D G := by
      funext i r y
      simp only [D,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,deriv_mul (h.diff i r y) (k.diff i r y),
        smul_eq_mul]
      ring
    refine ⟨ih h.1 k.1,?_⟩
    rw [he]
    exact (ih h.2 k.1).add (ih h.1 k.2)

end Model

end Tangential.Wall.Layer
