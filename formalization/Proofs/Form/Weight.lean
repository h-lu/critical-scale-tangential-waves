module
public import Proofs.Form.Decay

/-! Positive tangential weights with small logarithmic derivative.
The constant weight suffices on a finite period. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped ContDiff Topology

def transverse (p : Line) : Field := fun x => p x.2

lemma dx_transverse (p : Line) : dx (transverse p) = 0 := by
  ext x; simp [dx,transverse]
lemma dy_transverse (p : Line) : dy (transverse p) = transverse (deriv p) := rfl

structure Weight (t : Option ℝ) (p : Line) (d : ℝ) : Prop where
  smooth : ContDiff ℝ 1 p
  pos : ∀ z, 0 < p z
  le_one : ∀ z, p z ≤ 1
  slope : ∀ z, |deriv p z| ≤ d*p z
  integrable : IntegrableOn p (spanZ t)
  allowed : Allowed t (transverse p)

namespace Weight

def rational (d : ℝ) : Line := fun z => (1+(d*z)^2)⁻¹

lemma drational (d z : ℝ) : HasDerivAt (rational d)
    (-(2*(d*z)*d) / (1+(d*z)^2)^2) z := by
  unfold rational
  convert (((((hasDerivAt_id' z).const_mul d).pow 2).const_add 1).inv
    (by change 1 + (d*z)^2 ≠ 0; positivity)) using 1
  simp only [Pi.pow_apply]; ring

lemma rational_weight {d : ℝ} (hd : 0 < d) : Weight none (rational d) d := by
  constructor
  · unfold rational
    apply ContDiff.inv
    · fun_prop
    · intro x; positivity
  · intro z; unfold rational; positivity
  · intro z; exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  · intro z
    have hab := abs_of_nonneg (sq_nonneg (1+(d*z)^2))
    rw [(drational d z).deriv,abs_div,abs_neg,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hd,hab]
    have h : 2*|d*z| ≤ 1+(d*z)^2 := by
      nlinarith [sq_nonneg (1-|d*z|),sq_abs (d*z)]
    unfold rational
    rw [div_le_iff₀ (by positivity),sq (1+_),← mul_assoc,mul_assoc d,
      inv_mul_cancel₀ (by positivity),mul_one]
    exact (mul_le_mul_of_nonneg_right h hd.le).trans_eq (mul_comm _ _)
  · rw [spanZ,integrableOn_univ]
    exact (integrable_comp_mul_left_iff _ hd.ne').2 integrable_inv_one_add_sq
  · trivial

variable {p : Line} {t : Option ℝ} {d : ℝ} {f : Field}

lemma exists_weight (hd : 0 < d) (ha : Allowed t f) : ∃ p : Line, Weight t p d := by
  cases t with
  | none => exact ⟨_,rational_weight hd⟩
  | some T =>
    refine ⟨fun _ => 1,contDiff_const,fun _ => one_pos,fun _ => le_rfl,?_,?_,⟨ha.1,rfl⟩⟩
    · intro z; simpa using hd.le
    · exact integrableOn_const (by simp [spanZ])

variable (h : Weight t p d)
include h

lemma reg : ContDiff ℝ 1 (transverse p) := h.smooth.comp contDiff_snd
lemma diff : Differentiable ℝ (transverse p) := h.reg.differentiable one_ne_zero

lemma nonneg : 0 ≤ d := by
  have hp := h.pos 0
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.slope 0)) hp

lemma bound : NormalBound (transverse p) :=
  NormalBound.bounded h.reg.continuous (B := 1) (fun x => by
    change |p x.2| ≤ 1
    rw [abs_of_pos (h.pos _)]; exact h.le_one _)

lemma slope_bound (z : ℝ) : |deriv p z| ≤ d :=
  (h.slope z).trans (mul_le_of_le_one_right h.nonneg (h.le_one _))

lemma der_bound : NormalBound (dy (transverse p)) :=
  NormalBound.bounded ((h.smooth.continuous_deriv le_rfl).comp continuous_snd)
    (fun x => h.slope_bound x.2)

lemma localized (hf : NormalDecay f) : Localized t (transverse p * f) :=
  Localized.of_factor h.smooth.continuous h.integrable
    (B := 1) (fun z => by rw [abs_of_pos (h.pos z)]; exact h.le_one z) hf

lemma der_localized (hf : NormalDecay f) : Localized t (dy (transverse p) * f) := by
  have hc := h.smooth.continuous_deriv le_rfl
  have hi : IntegrableOn (deriv p) (spanZ t) :=
    (h.integrable.const_mul d).mono' hc.aestronglyMeasurable (Eventually.of_forall
      fun x => by simpa only [Real.norm_eq_abs] using h.slope x)
  exact Localized.of_factor hc hi h.slope_bound hf

end Weight
end Tangential

