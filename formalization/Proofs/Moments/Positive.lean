module
public import Proofs.Moments.Measure

/-! The squared-polynomial tests used for the origin and for the
decreasing ratios of successive normal derivatives. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
variable {f : Line} {μ : Measure ℝ}

namespace GaussianMoments
variable (h : GaussianMoments f μ)
include h

lemma quad (s a b c : ℝ) (hp : ∀ t : ℝ, 0 ≤ a+b*t+c*t^2) :
    0 ≤ a*f s + b*Gamma f s + c*Gamma (Gamma f) s := by
  have he := h.value 2 s
  change Gamma (Gamma f) s = _ at he
  rw [he,h.first,h.mass,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add' ((h.integrable _).const_mul _) ((h.int_first _).const_mul _),
    ← integral_add' (((h.integrable _).const_mul _).add ((h.int_first _).const_mul _))
      ((h.int 2 _).const_mul _)]
  apply integral_nonneg
  intro t
  simp only [Pi.add_apply]
  convert mul_nonneg (hp t) (gaussian_pos t s).le using 1
  ring

lemma quartic (a b c d e : ℝ)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ a+b*t+c*t^2+d*t^3+e*t^4) :
    0 ≤ a*f 0 + b*Gamma f 0 + c*Gamma^[2] f 0 + d*Gamma^[3] f 0 + e*Gamma^[4] f 0 := by
  have he := h.moment_zero 0
  have hh := h.moment_zero 1
  change f 0 = _ at he
  change Gamma f 0 = _ at hh
  have h₀ := (h.int_zero 0).const_mul a
  have h₁ := (h.int_zero 1).const_mul b
  have h₂ := (h.int_zero 2).const_mul c
  have h₃ := (h.int_zero 3).const_mul d
  have h₄ := (h.int_zero 4).const_mul e
  rw [h.moment_zero 4,h.moment_zero 3,h.moment_zero 2,hh,he]
  simp only [← integral_const_mul]
  rw [← integral_add' h₀ h₁,← integral_add' (h₀.add h₁) h₂,← integral_add' ((h₀.add h₁).add h₂) h₃,
    ← integral_add' (((h₀.add h₁).add h₂).add h₃) h₄]
  apply integral_nonneg_of_ae
  filter_upwards [h.ae] with t ht
  simpa only [Pi.zero_apply,Pi.add_apply,pow_zero,pow_one,mul_one] using hp t ht

end GaussianMoments

namespace CompletelyMonotone
variable (hc : CompletelyMonotone f) (h : EvenSmooth f)
include hc h

lemma log_convex {s : ℝ} (hp : 0 < f s) : Gamma f s ^ 2 ≤ f s * Gamma (Gamma f) s := by
  obtain ⟨μ,hm⟩ := hc.measure h
  have he := hm.quad s (Gamma f s ^ 2) (-2*f s*Gamma f s) (f s^2) (fun t => by
    convert sq_nonneg (Gamma f s-f s*t) using 1
    ring)
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

lemma linear_square (a b : ℝ) :
    0 ≤ b^2*f 0 + 2*a*b*Gamma f 0 + a^2*Gamma^[2] f 0 := by
  obtain ⟨μ,hm⟩ := hc.measure h
  have hh := hm.quad 0 (b^2) (2*a*b) (a^2) (fun t => by
    convert sq_nonneg (a*t+b) using 1
    ring)
  exact hh

lemma shifted_square (a b : ℝ) :
    0 ≤ b^2*Gamma f 0 + 2*a*b*Gamma^[2] f 0 + a^2*Gamma^[3] f 0 := by
  obtain ⟨μ,hm⟩ := hc.measure h
  simpa only [zero_mul,zero_add,add_zero] using hm.quartic 0 (b^2) (2*a*b) (a^2) 0 (fun t ht => by
    convert mul_nonneg ht (sq_nonneg (a*t+b)) using 1
    ring)

lemma quadratic_square (a b c : ℝ) :
    0 ≤ c^2*f 0 + 2*b*c*Gamma f 0 + (b^2+2*a*c)*Gamma^[2] f 0 +
      2*a*b*Gamma^[3] f 0 + a^2*Gamma^[4] f 0 := by
  obtain ⟨μ,hm⟩ := hc.measure h
  apply hm.quartic
  intro t _
  convert sq_nonneg (a*t^2+b*t+c) using 1
  ring

end CompletelyMonotone
end Tangential

