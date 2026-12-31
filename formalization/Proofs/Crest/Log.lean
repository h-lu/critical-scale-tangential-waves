module
public import Proofs.Crest.Gaussian

/-! Pointwise log-curvature bounds on the whole line from the two monotone quotients. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

def logD (k : Line) : Line := fun s => deriv k s / k s
def logDD (k : Line) : Line := fun s => deriv (deriv k) s / k s - logD k s^2

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma b_abs (s : ℝ) : rate k |s| = rate k s := by
  simp only [rate,Pi.div_apply,h.kc.gamma.abs,h.kc.abs]

lemma b_pos (s : ℝ) : 0 < rate k s :=
  ((h.fp_rate |s|).trans_le (h.k_ge (abs_nonneg _))).trans_eq (h.b_abs _)

lemma b_bound (s : ℝ) : rate k s ≤ rate k 0 := by
  rw [← h.b_abs s]
  exact h.k_rate self_mem_Ici (abs_nonneg _) (abs_nonneg _)

lemma log_eq (s : ℝ) : logD k s = -s*rate k s := by
  rw [logD,(h.kc.derivative s).deriv,rate,Pi.div_apply,← mul_div_assoc,neg_mul]

lemma log_D (s : ℝ) : HasDerivAt (logD k) (logDD k s) s := by
  refine ((deriv2 h.kc s).fun_div (h.kc.diff s).hasDerivAt (h.kp s).ne').congr_deriv ?_
  unfold logDD logD
  have := h.kp s
  field_simp

lemma log_lower (s : ℝ) : -rate k 0 ≤ logDD k s := by
  refine (neg_le_neg (h.b_bound s)).trans ?_
  have hp := h.kp s
  rw [logDD,h.log_eq,h.kc.second,rate,Pi.div_apply]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (h.kcm.log_convex h.kc hp) (sq_nonneg s)]

lemma comparison_R (s : ℝ) :
    deriv (deriv k) s / k s ≤ c.V s - 2*f s - (rate k 0 + 1 - 2*f 0) := by
  have he : -Af c.V f k |s| / k |s| ≤ -Af c.V f k 0 / k 0 :=
    h.comparison self_mem_Ici (abs_nonneg _) (abs_nonneg _)
  simp only [Af,h.kc.second,h.kc.abs,h.kc.gamma.abs,h.kc.gamma.gamma.abs,sq_abs,h.fc.abs,
    h.lines.V_even.abs,h.lines.V_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_mul,add_zero,neg_add_rev,neg_neg,sub_eq_add_neg] at he
  rw [h.kc.second,rate,Pi.div_apply]
  have h₀ := h.kp 0
  have hs := h.kp s
  field_simp at he ⊢
  linarith only [he]

lemma log_upper (s : ℝ) :
    logDD k s ≤ s^2/4 + 2*f 0*(1-gaussian (rate f 0) s) - rate k 0 - logD k s^2 := by
  rw [logDD]
  linarith only [h.comparison_R s,h.lines.V_upper s,h.gaussian_lower s]

end Law
end Tangential.Crest
