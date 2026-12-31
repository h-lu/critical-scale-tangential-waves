module
public import Proofs.Weak.Square

/-! A regularized reciprocal, equal to 1/(ε+s) near the entire nonnegative
ray and with bounded derivatives on the line. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Ground

def denom (ε : ℝ) : Line := fun s => ε+s*ramp 1 (2+4*s/ε)
def inv (ε : ℝ) : Line := fun s => (denom ε s)⁻¹

variable {ε : ℝ} (he : 0 < ε)
include he
lemma denom_right {s : ℝ} (hs : -ε/4 < s) : denom ε s = ε+s := by
  unfold denom
  rw [ramp_right one_pos,mul_one]
  rw [← sub_le_iff_le_add',le_div_iff₀ he]
  linarith

lemma denom_left {s : ℝ} (hs : s < -ε/2) : denom ε s = ε := by
  unfold denom
  rw [ramp_left one_pos,mul_zero,add_zero]
  rw [← le_sub_iff_add_le',div_le_iff₀ he]
  linarith

lemma denom_lower (s : ℝ) : ε/2 ≤ denom ε s := by
  by_cases h : s < -ε/2
  · rw [denom_left he h]; linarith
  by_cases h' : -ε/4 < s
  · rw [denom_right he h']; linarith
  have hh : ramp 1 (2+4*s/ε) ≤ 1 := Real.smoothTransition.le_one _
  unfold denom
  nlinarith [mul_le_mul_of_nonpos_left hh (show s ≤ 0 by linarith)]

lemma smooth : ContDiff ℝ ∞ (inv ε) := by
  have hr : ContDiff ℝ ∞ (fun s => ramp 1 (2+4*s/ε)) :=
    (ramp_reg 1).comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => 2+4*s/ε))
  have hd : ContDiff ℝ ∞ (denom ε) := contDiff_const.add (contDiff_id.mul hr)
  exact hd.inv (fun s => (lt_of_lt_of_le (half_pos he) (denom_lower he s)).ne')

lemma val {s : ℝ} (hs : 0 ≤ s) : inv ε s = (ε+s)⁻¹ := by
  rw [inv,denom_right he (by linarith)]

lemma der {s : ℝ} (hs : 0 ≤ s) : deriv (inv ε) s = -(inv ε s)^2 := by
  have h : inv ε =ᶠ[𝓝 s] (fun x => (ε+x)⁻¹) := by
    filter_upwards [lt_mem_nhds (show -ε/4 < s by linarith)] with x hx
    rw [inv,denom_right he hx]
  rw [h.deriv_eq, val he hs]
  have hd := (((hasDerivAt_id' s).const_add ε).inv (by positivity)).deriv
  exact hd.trans (by rw [inv_pow]; ring)

lemma bound (s : ℝ) : |inv ε s| ≤ (ε/2)⁻¹ := by
  have hp := half_pos he
  have hd := denom_lower he s
  rw [inv,abs_of_pos (inv_pos.mpr (hp.trans_le hd))]
  exact one_div_le_one_div_of_le hp hd |>.trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

lemma bound_deriv : ∃ C : ℝ, ∀ s, |deriv (inv ε) s| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -ε) (b := 0)).exists_bound_of_continuousOn
    ((smooth he).continuous_deriv (by simp)).continuousOn
  refine ⟨max C ((ε/2)⁻¹^2),fun s => ?_⟩
  rcases le_total 0 s with hs|hs
  · rw [der he hs,abs_neg,abs_pow]
    exact le_max_of_le_right (pow_le_pow_left₀ (abs_nonneg _) (bound he s) 2)
  rcases le_or_gt (-ε) s with h|h
  · exact le_max_of_le_left (hC s ⟨h,hs⟩)
  have hz : inv ε =ᶠ[𝓝 s] (fun _ => ε⁻¹) := by
    filter_upwards [gt_mem_nhds (show s < -ε/2 by linarith)] with x hx
    rw [inv,denom_left he hx]
  simp only [hz.deriv_eq,deriv_const',abs_zero]
  exact le_max_of_le_right (sq_nonneg _)

end Ground
end Tangential

