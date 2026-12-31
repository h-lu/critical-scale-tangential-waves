module
public import Proofs.PhaseProjection.Turn

/-! The cosine column of the Cartesian differential solves the rescaled ground state equation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

lemma near (hp : center y ∈ band g c) (hg : g.Admissible) (q : Point) :
    ∀ᶠ r : ℝ in 𝓝 0, center y + r • q ∈ band g c := by
  have hc : ContinuousAt (fun r : ℝ => center y + r • q) 0 := by fun_prop
  exact hc.eventually ((open_band hg c).mem_nhds (show center y + (0:ℝ) • q ∈ band g c by simpa))

lemma same_upper (g : Geometry) (c : Cells) (y r s : ℝ) :
    PhaseScale.upper g c (center y + r • ex) s = PhaseScale.upper g c (center y) s := by
  simp [PhaseScale.upper,PhaseScale.restore,PhaseScale.length,PhaseDecay.stretchLine,
    PhaseScalar.base,ex]

variable (d : PhaseBuild.Built g c A I)

def column (y : ℝ) := step ex (U d) (center y)
def variation (y : ℝ) := step ex (W₁ d) (center y)

lemma velocity_x (y : ℝ) : step ex (V₀ d) (center y) = 0 := by
  funext s
  have hh := turn_x (u_reg d) (k_reg d) (inside d y) s
  rw [sine,Pi.zero_apply,mul_zero] at hh
  apply (axis_line (v_reg d) (inside d y) ex s).unique
  rw [Built.velocity]
  exact hh

lemma velocity_y (y s : ℝ) :
    step ey (V₀ d) (center y) s = PhaseLinear.level g c y * -column d y s := by
  have hh := turn_y (u_reg d) (k_reg d) (inside d y) s
  rw [PhaseLinear.speed] at hh
  apply (axis_line (v_reg d) (inside d y) ey s).unique
  rw [Built.velocity]
  exact hh

lemma equation (y s : ℝ) :
    -deriv (deriv (column d y)) s + 2 * lower g c y s * column d y s =
      -(PhaseLinear.level g c y)^2 * column d y s := by
  have hp := inside d y
  have hu := axis_line (u_reg d) hp ex s
  have hl := (((hu.const_mul (PhaseScale.upper g c (center y) s)).const_mul 2).sub
    (hu.fun_mul hu)).sub (axis_line (u_reg d).normal.normal hp ex s)
  have hr := turn_x (v_reg d) (k_reg d) hp s
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [near hp d.geo ex] with r h
    have hh := Built.momentum d h s
    simp only [potential,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,same_upper] at hh
    exact hh))
  rw [normal_twice (u_reg d) hp,zero_smul,add_zero,PhaseLinear.speed,velocity_y,
    top d y,PhaseLinear.value,Pi.sub_apply] at he
  unfold column at *
  linear_combination he

end Tangential.PhaseProjection
