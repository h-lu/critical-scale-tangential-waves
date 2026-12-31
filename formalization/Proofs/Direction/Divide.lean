module
public import Proofs.Direction.Average

/-! Tangential division preserves decay of every derivative, with an exact value at the zero. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {f : Field} (r : ℝ)

lemma SmoothRapid.average (h : SmoothRapid f) (k : ℕ) :
    SmoothRapid (Deformation.average r k f) := by
  intro n
  induction n generalizing k f with
  | zero =>
    refine ⟨fun _ => average_smooth r k h.smooth,?_⟩
    intro b hb
    obtain ⟨C,hC,H⟩ := h.decay.2 b hb
    refine ⟨C,hC,fun _ p => ?_⟩
    rw [← Real.norm_eq_abs]
    unfold Deformation.average
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C * exp (-b * |p.1|))
      ?_).trans (by simp)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht.1 k)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
      (H () (p.1,r+t*(p.2-r)))
  | succ n ih =>
    refine ⟨ih h k,?_,?_⟩
    · simp only [dx_average r k h.smooth]
      exact ih h.x k
    · simp only [dy_average r k h.smooth]
      exact ih h.y (k+1)

def divided (f : Field) (r : ℝ) := average r 0 (dy f)

lemma SmoothRapid.divided (h : SmoothRapid f) : SmoothRapid (Deformation.divided f r) :=
  h.y.average r 0

lemma divided_center (s : ℝ) : divided f r (s,r) = dy f (s,r) := by
  simp [divided,average]

lemma mul_divided (h : SmoothRapid f) (s z : ℝ) :
    (z-r) * divided f r (s,z) = f (s,z) - f (s,r) := by
  let g := fun t => f (s,r+t*(z-r))
  let d := fun t => (z-r) * dy f (s,r+t*(z-r))
  have hh (t : ℝ) : HasDerivAt g (d t) t := by
    have ha : HasDerivAt (fun a => r+a*(z-r)) (z-r) t := by
      simpa using ((hasDerivAt_id' t).mul_const (z-r)).const_add r
    unfold d
    rw [mul_comm]
    exact (slice_y (h.smooth.differentiable (by simp)) (s,r+t*(z-r))).comp t ha
  have hd : Continuous d := continuous_const.mul (h.y.smooth.continuous.comp (by
    show Continuous (fun t : ℝ => (s,r+t*(z-r)))
    fun_prop))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hd.intervalIntegrable 0 1)
  simpa [divided,average,intervalIntegral.integral_const_mul,d,g] using he

end Tangential.Deformation

