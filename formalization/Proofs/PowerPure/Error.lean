module
public import Proofs.PowerPure.Forcing

/-! Pointwise error estimate for the scalar equation after tangential truncation. -/
@[expose] public noncomputable section
namespace Tangential.PowerPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice PowerAxis TubeMeasure Deformation PowerForm
open scoped RealInnerProductSpace


def cost (ρ M B C d : ℝ) := (2+3*ρ^2*M)*B+d*C

lemma cost_pos {ρ M B C d : ℝ} (hM : 0 < M) (hB : 0 < B) (hC : 0 < C) (hd : 0 < d) :
    0 < cost ρ M B C d := by
  unfold cost
  positivity

private lemma pair {a b x y X Y : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ X)
    (hx : |x| ≤ Y) (hy : |y| ≤ Y) : |a*x-b*y| ≤ 2*(X*Y) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))

lemma estimate {ρ M B C d T q q₁ q₂ p p₁ p₂ r y a b w F G : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hC : 0 < C) (hB : 0 < B) (hM : 0 < M)
    (he : -(ρ^2)*p₂ + b*p₁ + p*a = d*r)
    (hc : |q| ≤ 1) (hc₁ : |q₁| ≤ M/T) (hc₂ : |q₂| ≤ M/T)
    (hb : |b| ≤ 1/T) (ha : |w-a| ≤ 1/T) (hp : |p| ≤ B*F) (hp₁ : |p₁| ≤ B*F)
    (hr : |q*r-y| ≤ C/T*G) (hF : 0 ≤ F) (hG : 0 ≤ G) :
    |w*(q*p) - ρ^2*(q₂*p + 2*q₁*p₁ + q*p₂) - d*y| ≤ cost ρ M B C d/T*(F+G) := by
  have h₁ : |q*((w-a)*p-b*p₁)| ≤ 2*(1/T*(B*F)) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (pair ha hb hp hp₁)
  have h₂ : |ρ^2*(q₂*p+2*q₁*p₁)| ≤ ρ^2*(3*(M/T*(B*F))) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (sq_nonneg _)
    rw [mul_assoc 2,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,abs_mul]
    have h₃ := mul_le_mul hc₂ hp (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul hc₁ hp₁ (abs_nonneg _) (by positivity)
    linarith only [h₃,h₄]
  have h₃ : |d*(q*r-y)| ≤ d*(C/T*G) := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hr hd.le
  rw [show w*(q*p) - ρ^2*(q₂*p + 2*q₁*p₁ + q*p₂) - d*y =
      q*((w-a)*p-b*p₁) - ρ^2*(q₂*p+2*q₁*p₁) + d*(q*r-y) by linear_combination q*he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  unfold cost
  exact (le_add_of_nonneg_right (show 0 ≤ d*C/T*F + (2+3*ρ^2*M)*B/T*G by positivity)).trans_eq (by ring)

end Tangential.PowerPure
