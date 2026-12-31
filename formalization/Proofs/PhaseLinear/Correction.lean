module
public import Proofs.PhaseLinear.Axis

/-! The lower correction is the physical upper coefficient minus the first zero-action wave coefficient. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLinear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseScale PhaseLaw PhasePoly PhaseStep PhaseBuild
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v w z a B b f : Data}
  {k l : Point → ℝ} {D M W V R : ℝ → Data} {K : ℝ → Point → ℝ}

open Built
variable (d : PhaseBuild.Built g c A I)

def upperTerm := Wall.Expansion.term d.coeff.T 1
def waveTerm : Field := fun x => W₁ d (center x.1) x.2
def correction := upperTerm d - waveTerm d

lemma smooth_upper : ContDiff ℝ ∞ (upperTerm d) := (d.coeff.trace.source 1).smooth

lemma smooth_wave : ContDiff ℝ ∞ (waveTerm d) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (PhaseJoint.smoothAt (w_reg d).family (inside d x.1) x.2).comp x
    (f:=fun z : Pt => (center z.1,z.2)) (by unfold center; fun_prop)

lemma polynomial : ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y s,
    |correction d (y,s)| ≤ C * (1+|s|)^N := by
  obtain ⟨C,hC,N,hb⟩ := (d.coeff.trace.source 1).bound 0 0
  obtain ⟨B,hB,ha⟩ := (w_reg d).bound d.act d.geo d.range.2 one_pos 0
  refine ⟨N,C+B,add_pos hC hB,fun y s => ?_⟩
  have hu : |upperTerm d (y,s)| ≤ C*(1+|s|)^N := by
    simpa [mixed,upperTerm] using hb y s
  have hv : |waveTerm d (y,s)| ≤ B := by
    have hh := ha _ (PhaseReference.center d (y,s))
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))).trans hh
  rw [correction,Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add hu (hv.trans (le_mul_of_one_le_right hB.le
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))))

lemma normal_derivative (y s : ℝ) :
    dn (U d) (center y) s = deriv (g.B₀ c.upper y) s - deriv (g.B₀ c.lower y) s := by
  have hs (f : Line) (hf : ContDiff ℝ 2 f) : DifferentiableAt ℝ (g.B₀ f y) s := by
    unfold Geometry.B₀
    exact (hf.differentiable (by decide) _ |>.comp s
      (f:=fun r => third (g.κ y)*r) (by fun_prop)).const_mul _
  rw [dn,value]
  exact deriv_sub (hs _ d.act.lines.1.1) (hs _ d.act.lines.2.1.1)

lemma wave_equation (y s : ℝ) :
    -dy (dy (waveTerm d)) (y,s) + 2 * lower g c y s * waveTerm d (y,s) +
      2 * upperTerm d (y,s) * (g.B₀ c.upper y s - lower g c y s) =
      g.curvature y * (deriv (g.B₀ c.upper y) s - deriv (g.B₀ c.lower y) s) := by
  have he := Built.first_force d (inside d y) s
  rw [normal_derivative,top d y,value,Pi.sub_apply,upper_one,bend_center,slow,
    zero_turn,zero_turn,Pi.zero_apply] at he
  change -dn (dn (W₁ d)) (center y) s + 2 * lower g c y s * W₁ d (center y) s +
    2 * Wall.Expansion.term d.coeff.T 1 (y,s) * (g.B₀ c.upper y s - lower g c y s) = _
  linarith only [he]

theorem lower_correction : g.LowerCorrection c (correction d) := by
  refine ⟨(smooth_upper d).sub (smooth_wave d),polynomial d,fun y s => ?_⟩
  have he := PhaseShift.upper d.geo d.upper d.coeff.trace y s
  have hw := wave_equation d y s
  rw [correction,dy_sub ((smooth_upper d).differentiable (by simp))
    ((smooth_wave d).differentiable (by simp)),
    dy_sub (diff_dy ((smooth_upper d).of_le (by simp)))
      (diff_dy ((smooth_wave d).of_le (by simp))),Pi.sub_apply,Pi.sub_apply]
  unfold lower upperTerm at hw
  unfold upperTerm
  unfold PhaseShift.crossing at he
  linear_combination he - hw

end Tangential.PhaseLinear
