module
public import Proofs.WaveLocal.Gradient
public import Proofs.Neumann.Test

/-! Recovering the Hessian from its action in a nonzero direction and its trace. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

def density (u : Field) (p : Pt) : ℝ :=
  dx (dx u) p ^ 2 + 2 * dx (dy u) p ^ 2 + dy (dy u) p ^ 2

lemma algebra (A B C m n : ℝ) (hv : 1 ≤ m^2+n^2) :
    A^2+2*B^2+C^2 ≤ 3*((A*m+B*n)^2+(B*m+C*n)^2)+2*(A+C)^2 := by
  have he : (A^2+2*B^2+C^2-2*(A+C)^2)*(m^2+n^2) ≤
      3*((A*m+B*n)^2+(B*m+C*n)^2) := by
    linarith only [sq_nonneg (A*m+B*n+(A+C)*m),sq_nonneg (B*m+C*n+(A+C)*n)]
  nlinarith only [he,hv,sq_nonneg (A*m+B*n),sq_nonneg (B*m+C*n),
    mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 3*((A*m+B*n)^2+(B*m+C*n)^2) by positivity)]

lemma symmetry (hs : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) :
    EqOn (dy (dx u)) (dx (dy u)) S := by
  have hi {v : Field} (hv : ContDiffOn ℝ ∞ v S) :=
    (weak_iff hs).mp (smooth_weak hs (hv.of_le (by simp)))
  obtain ⟨hx,hy⟩ := coord_smooth hs hu
  have he : dy (dx u) =ᵐ[μ S] dx (dy u) :=
    (hi hx).2.ae_eq (weak_commute (hi hu).1 (hi hy).1 (hi hu).2)
  exact Flat.pointwise hs he (coord_smooth hs hx).2.continuousOn
    (coord_smooth hs hy).1.continuousOn

lemma hessian (hs : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (hp : c.φ p ∈ S) :
    density u (c.φ p) ≤
      3*(dx (dx u ∘ c.φ) p ^ 2 + dx (dy u ∘ c.φ) p ^ 2) + 2*(lap u (c.φ p))^2 := by
  let w := c.axes.rot (1,c.a p)
  have hn : 1 ≤ w.1^2+w.2^2 := by
    have he : w.1*w.1+w.2*w.2 = 1*1+c.a p*c.a p := c.axes.dot _ _
    nlinarith only [he,sq_nonneg (c.a p)]
  have hd {f : Field} (hf : ContDiffOn ℝ ∞ f S) :
      dx (f ∘ c.φ) p = dx f (c.φ p)*w.1 + dy f (c.φ p)*w.2 := by
    have hf' := (hf.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)
    have hc := c.direct.differentiable (by simp) p
    rw [dx_eq (hf'.comp p hc),fderiv_comp p hf' hc,ContinuousLinearMap.comp_apply,
      c.direct_d,gradient_apply hf']
    simp only [zero_add,mul_one,w,dot2,grad]
  rw [hd (coord_smooth hs hu).1,hd (coord_smooth hs hu).2,symmetry hs hu hp]
  exact algebra _ _ _ _ _ hn

variable (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η)
  (hP : IsOpen P) (hsub : P ⊆ O) (hp : ∀ p ∈ P, ∀ᶠ w in 𝓝 p, η w = 1)
include hs h hc hP hsub hp

lemma direction_ae {e : H S} (he : Rep (Wall.inverse S e) (jet u))
    (q : Pt) (hv : ContDiffOn ℝ ∞ v S) (hq : Wall.coord (jet u) q = v) :
    ⇑(gradD hs h hc (c.axes.rot.symm q) e) =ᵐ[μ (side P)] dx (v ∘ c.φ) := by
  have hr := rotated_ae hs h hc he (c.axes.rot.symm q) hP hp
  rw [ContinuousLinearEquiv.apply_symm_apply,hq] at hr
  have hw := weak_side hP (weak_of_deriv (gradient_deriv hs h hc (c.axes.rot.symm q) e))
  have hi : ContDiffOn ℝ ∞ (v ∘ c.φ) (side P) :=
    hv.comp c.direct.contDiffOn (fun x hx => (h.inside x (hsub hx.2)).mpr hx.1)
  exact (hw.congr_ae hr).ae_eq (((weak_iff (side_open hP)).mp
    (smooth_weak (side_open hP) (hi.of_le (by simp)))).1)

end Tangential.WaveLocal
