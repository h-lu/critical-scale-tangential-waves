module
public import Proofs.Moments.Potential

/-! Differential comparisons in the normal coordinate. -/
public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {f g : Line} {s : ℝ}

lemma EvenSmooth.derivative (h : EvenSmooth f) (s : ℝ) :
    HasDerivAt f (-(s * Gamma f s)) s := by
  rw [h.coord,neg_neg]; exact (h.diff _).hasDerivAt

lemma EvenSmooth.abs (h : EvenSmooth f) (s : ℝ) : f |s| = f s := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
  rw [abs_of_nonpos hs,h.even]

lemma EvenSmooth.second (h : EvenSmooth f) (s : ℝ) :
    deriv (deriv f) s = -Gamma f s+s^2*Gamma (Gamma f) s := by
  have he : deriv f = fun t => -(t * Gamma f t) := funext fun t => (h.derivative t).deriv
  rw [he,((hasDerivAt_id' _).fun_mul (h.gamma.derivative s)).fun_neg.deriv]
  ring

lemma CompletelyMonotone.next (h : CompletelyMonotone f) : CompletelyMonotone (Gamma f) := by
  intro n
  simpa only [Function.iterate_succ_apply] using h (n+1)

lemma CompletelyMonotone.anti (h : CompletelyMonotone f) (he : EvenSmooth f) :
    AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) he.smooth.continuous.continuousOn
    he.diff.differentiableOn
  rw [interior_Ici]
  intro t ht
  rw [(he.derivative t).deriv]
  exact neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp ht).le (h 1 t (mem_Ioi.mp ht).le))

lemma CompletelyMonotone.bound (h : CompletelyMonotone f) (he : EvenSmooth f) (s : ℝ) :
    f s ≤ f 0 := by
  rw [← he.abs]
  exact h.anti he self_mem_Ici (abs_nonneg s) (abs_nonneg s)

lemma CompletelyMonotone.ratio (h : CompletelyMonotone f) (he : EvenSmooth f)
    (hf : ∀ s, 0 < f s) : AntitoneOn (f := Gamma f/f) (Ici 0) := by
  have hd (s : ℝ) := (he.gamma.derivative s).div (he.derivative s) (hf s).ne'
  have hh : Differentiable ℝ (Gamma f/f) := fun s => (hd s).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hh.continuous.continuousOn hh.differentiableOn
  rw [interior_Ici]
  intro t ht
  rw [(hd t).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (h.log_convex he (hf t)) (mem_Ioi.mp ht).le]

lemma compare_on_right {df dg : Line} (hf : ∀ s, HasDerivAt f (df s) s)
    (hg : ∀ s, HasDerivAt g (dg s) s) (h0 : f 0 ≤ g 0) (hs : 0 ≤ s)
    (hd : ∀ t ∈ Ioo 0 s, df t ≤ dg t) : f s ≤ g s := by
  rcases hs.eq_or_lt with rfl|hs
  · exact h0
  obtain ⟨x,hx,he⟩ := mv_step (u := fun t => g t-f t) (v := fun t => dg t-df t)
    (fun t _ => (hg t).fun_sub (hf t)) hs
  linarith only [he,h0,mul_nonneg hs.le (sub_nonneg.mpr (hd x hx))]

lemma compare_quadratic {a b : ℝ} (h : EvenSmooth f)
    (h0 : f 0 ≤ a) (h1 : ∀ t, 0 < t → -Gamma f t ≤ b) (s : ℝ) : f s ≤ a + b*s^2/2 := by
  have hp (x : ℝ) : HasDerivAt (fun t => a+b*t^2/2) (b*x) x := by
    convert ((((hasDerivAt_id' x).fun_pow 2).const_mul b).div_const 2).const_add a using 1
    norm_num; ring
  rw [← h.abs s,← sq_abs s]
  refine compare_on_right h.derivative hp (by simpa) (abs_nonneg _) ?_
  intro t ht
  linarith only [mul_le_mul_of_nonneg_right (h1 _ ht.1) ht.1.le]

end Tangential

