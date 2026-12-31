module
public import Proofs.Crest.Ell
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! From decreasing rates to the Gaussian majorants used in the bounded region. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

lemma transport {f : Line} {b : ℝ} (hf : EvenSmooth f) (hp : ∀ s, 0 < f s)
    (hb : ∀ s, 0 ≤ s → rate f s ≤ b) (s : ℝ) : f 0 ≤ f s * exp (b*s^2/2) := by
  let F := fun t => f t * exp (b*t^2/2)
  have hd (t : ℝ) : HasDerivAt F (t*(b*f t - Gamma f t) * exp (b*t^2/2)) t := by
    refine ((hf.derivative t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul b).div_const 2).exp).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro t ht
    rw [(hd t).deriv]
    exact mul_nonneg (mul_nonneg (mem_Ioi.mp ht).le
      (sub_nonneg.mpr ((div_le_iff₀ (hp t)).mp (hb t (mem_Ioi.mp ht).le)))) (exp_pos _).le
  simpa only [F,hf.abs,sq_abs,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,exp_zero,mul_one]
    using hm self_mem_Ici (abs_nonneg s) (abs_nonneg s)

lemma box_convex {f : ℝ} (hf : 0 < f) (x : ℝ) :
    ConvexOn ℝ univ (fun p => f * exp (p*x/2)-1-p) := by
  refine ⟨convex_univ,fun a _ b _ u v hu hv he => ?_⟩
  have hh := convexOn_exp.2 (mem_univ (a*x/2)) (mem_univ (b*x/2)) hu hv he
  simp only [smul_eq_mul] at hh ⊢
  rw [show (u*a+v*b)*x/2 = u*(a*x/2)+v*(b*x/2) by ring]
  linarith only [he,mul_le_mul_of_nonneg_left hh hf.le]

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma start_bound (s : ℝ) : f 0 ≤ f s*exp (rate f 0*s^2/2) :=
  transport h.fc h.fp (fun _ ht => h.f_rate self_mem_Ici ht ht) s

lemma gaussian_lower (s : ℝ) : f 0 * gaussian (rate f 0) s ≤ f s := by
  rw [gaussian,neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact h.start_bound s

lemma slope_upper (s : ℝ) : Gamma f 0 ≤ rate f s * f s * exp (21*s^2/20) := by
  rw [rate_mul (h.fp _),show 21*s^2/20 = (21/10)*s^2/2 by ring]
  exact transport h.fc.gamma h.gp (fun _ ht => (h.ell ht).1) s

lemma c_upper {s : ℝ} (hs : 0 ≤ s) :
    k s/f s ≤ max (f s*exp (rate f s*s^2/2)-1-rate f s) (f s*exp (5*s^2/6)-8/3) := by
  have h₁ : k s/f s ≤ k 0/f 0 := h.ratio self_mem_Ici hs hs
  have h₂ := (box_convex (h.fp s) (s^2)).le_max_of_mem_Icc (mem_univ _) (mem_univ _)
    (show rate f 0 ∈ Icc (rate f s) (5/3) from ⟨h.f_rate self_mem_Ici hs hs,h.central_rate.le⟩)
  rw [show (5/3)*s^2/2 = 5*s^2/6 by ring,
    show f s*exp (5*s^2/6)-1-5/3 = f s*exp (5*s^2/6)-8/3 by ring] at h₂
  exact le_trans (by linarith only [h₁,h.origin,h.start_bound s]) h₂

end Law
end Tangential.Crest
