module
public import Proofs.Band.Source

/-! The two signs in the scalar Green formula eliminate the
derivative at the interior section of the half-period. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Tail Real
open scoped Topology ContDiff
variable {c : Cells} {f g : Field}

lemma project (hc : c.Lines) (hf : Core 0 f) (hg : Core 0 g)
    (he : lap f = (2:ℝ) • (liftLine c.upper * f) - g) (z : ℝ) :
    proj c.φplus (dy (dy f)) z = c.μ^2*proj c.φplus f z - proj c.φplus g z := by
  have hm := hc.upper_mode.1
  have hφ := hm.decay hc.isUpper.confines
  have hi := mode_x hc hm (c2 hf.smooth) hf.decay hf.first.decay hf.first.first.decay z
  have hv : Integrable (fun s => f (s,z)*deriv (deriv c.φplus) s) :=
    (hf.decay.prod (hm.second_decay hc.isUpper.confines hc.1)).slice z
  have hk : Integrable (fun s => c.μ^2*(f (s,z)*c.φplus s)) :=
    ((hf.decay.prod hφ).slice z).const_mul _
  have hl : Integrable (fun s => g (s,z)*c.φplus s) := (hg.decay.prod hφ).slice z
  apply add_right_cancel (b:=proj c.φplus (dx (dx f)) z)
  conv_rhs => rw [hi]
  unfold proj
  have hi₁ : Integrable (fun s => dy (dy f) (s,z)*c.φplus s) :=
    (hf.second.second.decay.prod hφ).slice z
  have hi₂ : Integrable (fun s => dx (dx f) (s,z)*c.φplus s) :=
    (hf.first.first.decay.prod hφ).slice z
  have hi₃ : Integrable (fun s => c.μ^2*(f (s,z)*c.φplus s) - g (s,z)*c.φplus s) := hk.sub hl
  rw [← integral_const_mul,← integral_sub hk hl,← integral_add hi₃ hv,
    ← integral_add hi₁ hi₂]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hh := congrArg (· * c.φplus s) (congrFun he (s,z))
  simp only [lap,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine] at hh
  linarith only [hh,congrArg (f (s,z) * ·) (hm.2.2.2 s)]

namespace Family
variable (r : Family c)

def p (n : ℕ) := proj c.φplus (r.H n)
def q (n : ℕ) := proj c.φplus (dy (r.H n))
def J (ν : ℝ) (n : ℕ) :=
  (∫ z in (0:ℝ)..r.T n/2, exp (ν*z)*proj c.φplus (r.S n) z) / r.A n

lemma green (n : ℕ) {ν : ℝ} (hν : ν^2 = c.μ^2) :
    r.J ν n = (exp (ν*(r.T n/2))*(ν*r.p n (r.T n/2)-r.q n (r.T n/2)) -
      (ν*r.p n 0-r.q n 0))/r.A n := by
  have hφ := r.lines.upper_mode.1.decay r.lines.isUpper.confines
  have hf := r.core n
  have hg := r.src_core n
  have h := Tail.green (ν:=ν) (g:=proj c.φplus (r.S n))
    (proj_deriv hf.diff hf.decay hf.second.decay hφ)
    (fun z => by
      rw [hν,← project r.lines hf hg ((r.mode n).pde r.lines)]
      exact proj_deriv hf.second.diff hf.second.decay hf.second.second.decay hφ z)
    (continuous_iff_continuousAt.mpr fun z =>
      (proj_deriv hg.diff hg.decay hg.second.decay hφ z).continuousAt) 0 (r.T n/2)
  rw [mul_zero,exp_zero,one_mul] at h
  exact congrArg (· / r.A n) h

lemma difference (n : ℕ) :
    (2*c.μ*(r.p n 0 / r.A n) + r.J c.μ n - r.J (-c.μ) n +
      (1-(r.A n)⁻¹^2)*r.q n (r.T n/2))/(c.μ*(1+(r.A n)⁻¹^2)) = r.p n (r.T n/2) := by
  have hμ := r.lines.mu_pos
  have hA := r.A_pos n
  rw [r.green n rfl,r.green n (neg_sq c.μ),neg_mul,exp_neg,
    show exp (c.μ*(r.T n/2)) = r.A n from rfl]
  field_simp
  ring

end Family
end Tangential.Band
