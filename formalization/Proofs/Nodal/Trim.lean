module
public import Proofs.Nodal.Equality

/-! Smooth scalar truncations, identically zero near a cut, with a
derivative bound independent of the truncation scale. -/
@[expose] public noncomputable section
namespace Tangential.Nodal
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {x ε : ℝ}

def flat (x : ℝ) := x * ramp 1 (x^2)
def trim (ε x : ℝ) := ε * flat (x/ε)

lemma flat_smooth : ContDiff ℝ ∞ flat := contDiff_id.mul ((ramp_reg 1).comp (contDiff_id.pow 2))

lemma flat_eq (h : 1 < |x|) : flat =ᶠ[𝓝 x] id := by
  filter_upwards [(continuous_abs.tendsto x).eventually (lt_mem_nhds h)] with y hy
  have hh : 3*1/4 ≤ y^2 := by nlinarith only [sq_abs y,show 1 < |y| from hy]
  exact (congrArg (y * ·) (ramp_right one_pos hh)).trans (mul_one _)

lemma flat_bound : ∃ C, ∀ x, |deriv flat x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (flat_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 C,fun x => ?_⟩
  rcases le_or_gt |x| 1 with h|h
  · exact (hC x (abs_le.mp h)).trans (le_max_right ..)
  rw [(flat_eq h).deriv_eq,deriv_id,abs_one]
  exact le_max_left _ _

lemma trim_smooth (ε : ℝ) : ContDiff ℝ ∞ (trim ε) :=
  contDiff_const.mul (flat_smooth.comp (contDiff_id.div_const ε))

lemma trim_left (he : 0 < ε) (h : |x| < ε/2) : trim ε x = 0 := by
  have hh : |x/ε| < 1/2 := by rw [abs_div,abs_of_pos he,div_lt_iff₀ he]; linarith
  have ht : (x/ε)^2 ≤ 1/4 := by nlinarith only [sq_abs (x/ε),hh,abs_nonneg (x/ε)]
  simp [trim,flat,ramp_left one_pos ht]

lemma trim_deriv (he : 0 < ε) (x : ℝ) : deriv (trim ε) x = deriv flat (x/ε) := by
  have hd := ((flat_smooth.differentiable (by simp) (x/ε)).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const ε)).const_mul ε
  exact hd.deriv.trans (by field_simp)

lemma trim_right (he : 0 < ε) (h : ε < |x|) : trim ε x = x ∧ deriv (trim ε) x = 1 := by
  have hh : 1 < |x/ε| := by rw [abs_div,abs_of_pos he,lt_div_iff₀ he,one_mul]; exact h
  have hu := flat_eq hh
  rw [trim_deriv he,hu.deriv_eq,deriv_id,trim,hu.eq_of_nhds,id_eq,mul_div_cancel₀ _ he.ne']
  exact ⟨rfl,rfl⟩

lemma trim_bound : ∃ C, ∀ n : ℕ, ∀ x, |trim (rate n) x| ≤ C*|x| ∧
    |deriv (trim (rate n)) x| ≤ C := by
  obtain ⟨C,hC⟩ := flat_bound
  refine ⟨C,fun n x => ?_⟩
  have hh (y) : |deriv (trim (rate n)) y| ≤ C := by rw [trim_deriv (rate_pos n)]; exact hC _
  have hd := (trim_smooth (rate n)).differentiable (by simp)
  have ht := line_dist_le (fun y => (hd y).hasDerivAt) hh x 0
  rw [trim_left (x := 0) (rate_pos n) (by rw [abs_zero]; exact half_pos (rate_pos n)),sub_zero,sub_zero] at ht
  exact ⟨ht,hh _⟩

end Tangential.Nodal

