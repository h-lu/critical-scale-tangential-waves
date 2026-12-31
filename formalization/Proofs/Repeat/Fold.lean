module
public import Proofs.Planar.Kernel

/-! Smooth even, periodic folds of the real axis. Their slopes
have modulus at most one. On the open half period the folds
converge pointwise to the identity. -/
@[expose] public noncomputable section
namespace Tangential.Repeat
open Real Filter Set
open scoped ContDiff Topology
variable {L z : ℝ} {n : ℕ}

def factor (n : ℕ) := 1-rate n
def angle (L z : ℝ) := tau/L*z
def fold (L : ℝ) (n : ℕ) (z : ℝ) :=
  arccos (factor n*cos (angle L z)) / (tau/L)

lemma factor_mem (n : ℕ) : factor n ∈ Ico 0 1 :=
  ⟨sub_nonneg.mpr (rate_le n),sub_lt_self _ (rate_pos n)⟩

lemma inner_mem (n : ℕ) (x : ℝ) : factor n*cos x ∈ Ioo (-1) 1 := by
  apply abs_lt.mp
  rw [abs_mul,abs_of_nonneg (factor_mem n).1]
  exact (mul_le_of_le_one_right (factor_mem n).1 (abs_cos_le_one x)).trans_lt (factor_mem n).2

lemma smooth (L : ℝ) (n : ℕ) : ContDiff ℝ ∞ (fold L n) := by
  unfold fold
  refine ContDiff.div_const (f := fun z => arccos (factor n * cos (angle L z))) ?_ _
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hm := inner_mem n (angle L x)
  have he : ContDiff ℝ ∞ (fun z => factor n*cos (angle L z)) := by unfold angle; fun_prop
  have h := (contDiffAt_arccos hm.1.ne' hm.2.ne).comp x he.contDiffAt
  exact h

lemma even (L : ℝ) (n : ℕ) (z : ℝ) : fold L n (-z) = fold L n z := by
  simp only [fold,angle,mul_neg,cos_neg]

lemma periodic (hl : 0 < L) (n : ℕ) : Function.Periodic (fold L n) L := by
  intro z
  simp only [fold,angle,mul_add,div_mul_cancel₀ _ hl.ne',tau,cos_add_two_pi]

lemma slope (hl : 0 < L) (n : ℕ) (z : ℝ) : |deriv (fold L n) z| ≤ 1 := by
  let x := angle L z
  have hi := inner_mem n x
  have ha : HasDerivAt (angle L) (tau/L) z := by
    unfold angle
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (tau/L)
  have hh := ((hasDerivAt_arccos hi.1.ne' hi.2.ne).comp z
    (((hasDerivAt_cos x).comp z ha).const_mul (factor n))).div_const (tau/L)
  have hk := (div_pos tau_pos hl).ne'
  have hd : deriv (fold L n) z =
      factor n*sin x / √(1-(factor n*cos x)^2) := by
    refine hh.deriv.trans ?_
    rw [← mul_assoc (factor n),← mul_assoc, mul_div_cancel_right₀ _ hk]
    ring
  rw [hd,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  have hs : 0 < 1 - (factor n*cos x)^2 := by nlinarith [hi.1,hi.2]
  have hp := sqrt_pos.mpr hs
  rw [div_le_iff₀ hp,one_mul,Real.le_sqrt (abs_nonneg _) hs.le,sq_abs]
  have h := pow_le_pow_left₀ (factor_mem n).1 (factor_mem n).2.le 2
  rw [one_pow] at h
  nlinarith only [h,congrArg (factor n ^ 2 * ·) (sin_sq_add_cos_sq x)]

lemma tends (hl : 0 < L) (hz : z ∈ Ioo 0 (L/2)) :
    Tendsto (fun n => fold L n z) atTop (𝓝 z) := by
  have hf : Tendsto factor atTop (𝓝 1) := by
    unfold factor
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub rate_lim
  have hk := div_pos tau_pos hl
  have hx : angle L z ≤ π := by
    unfold angle
    apply (mul_le_mul_of_nonneg_left hz.2.le hk.le).trans
    rw [← mul_div_assoc,div_mul_cancel₀ _ hl.ne',tau]
    linarith
  have hh := (continuous_arccos.continuousAt.tendsto.comp
    (hf.mul_const (cos (angle L z)))).div_const (tau/L)
  have hx' : 0 ≤ angle L z := (mul_pos hk hz.1).le
  rw [one_mul,arccos_cos hx' hx,angle,mul_div_cancel_left₀ _ hk.ne'] at hh
  exact hh

end Tangential.Repeat
