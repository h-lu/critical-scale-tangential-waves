module
public import Proofs.PowerFull.Near

/-! Pointwise commutation bound for cutting a divergence form equation. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace


def difference (ρ k V m div χ χx χy f fx fy w v vx vy : ℝ) :=
  ρ^2 * ((χx*f+χ*fx)*vx+(χy*f+χ*fy)*vy+V*(χ*f)*v) + k*(χ*f*v) - k*(χ*w*v) -
  ρ^2 * (div*(χ*v)+m*fx*(χx*v+χ*vx)+fy*(χy*v+χ*vy))

def cost (ρ M : ℝ) := 5+5*ρ^2*M

private lemma tri {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x*y*z| ≤ X*Y*Z := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)) hz
    (abs_nonneg _) (by have := (abs_nonneg _).trans hx
                       have := (abs_nonneg _).trans hy
                       positivity)

private lemma plus {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x+y| ≤ X+Y := (abs_add_le _ _).trans (add_le_add hx hy)

lemma estimate {ρ k V m div b₁ b₂ L a M T χ χx χy f fx fy w v vx vy F G : ℝ}
    (hn : Near ρ k T m b₁ b₂ V L a)
    (hd : ρ^2*div = ρ^2*(b₁*fx+b₂*fy) + m*(ρ^2*L+k)*f - m*(k+a)*w)
    (hc : |χ| ≤ 1) (hx : |χx| ≤ M/T) (hy : |χy| ≤ M/T)
    (hf : |f| ≤ F) (hfx : |fx| ≤ F) (hfy : |fy| ≤ F) (hw : |w| ≤ F)
    (hv : |v| ≤ G) (hvx : |vx| ≤ G) (hvy : |vy| ≤ G) :
    |difference ρ k V m div χ χx χy f fx fy w v vx vy| ≤ cost ρ M / T * F * G := by
  have h {x : ℝ} (hu : |x| ≤ F) : |χ*x| ≤ F := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hu
  have hc' {x : ℝ} (hu : |x| ≤ M/T) : |ρ^2*x| ≤ ρ^2*(M/T) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hm : |ρ^2*χx*m| ≤ ρ^2*(M/T)*2 := by
    rw [abs_mul]
    exact mul_le_mul (hc' hx) hn.top (abs_nonneg _) ((abs_nonneg _).trans (hc' hx))
  have he := plus (plus (plus (tri hn.principal (h hfx) hvx)
    (tri hn.potential (h hf) hv)) (tri hn.source (h hw) hv))
    (plus (plus (tri (abs_neg _ |>.trans_le hn.normal) (h hfx) hv)
                (tri (abs_neg _ |>.trans_le hn.tangent) (h hfy) hv))
      (plus (plus (tri (hc' hx) hf hvx) (tri (abs_neg _ |>.trans_le hm) hfx hv))
            (plus (tri (hc' hy) hf hvy) (tri (abs_neg _ |>.trans_le (hc' hy)) hfy hv))))
  refine le_trans (le_of_eq (congrArg abs ?_)) (he.trans_eq ?_)
  · unfold difference
    linear_combination -χ*v*hd
  · unfold cost
    ring

end Tangential.PowerFull
