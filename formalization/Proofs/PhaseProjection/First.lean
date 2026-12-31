module
public import Proofs.PhaseProjection.Leading

/-! Cartesian differentiation of the order-one system at zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

variable (d : PhaseBuild.Built g c A I)

lemma transverse (y s : ℝ) :
    g.curvature y * s * (PhaseLinear.level g c y * -column d y s) +
        step ey (V₁ d) (center y) s =
      K₁ d (center y) * -column d y s + PhaseLinear.level g c y * -variation d y s := by
  have hp := inside d y
  have hl := ((axis_line (v_reg d) hp ey s).const_mul
    (g.curvature y * s)).add (axis_line (z_reg d) hp ey s)
  have hr := (slow_step (u_reg d) hp (sine d) s).add
    ((turn_y (u_reg d) (l_reg d) hp s).add (turn_y (w_reg d) (k_reg d) hp s))
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [near hp d.geo ey] with r h
    have hh := Built.first_gap d h s
    have ha : bend g (center y + r • ey) s = g.curvature y * s := by
      simp [bend,PhaseUpper.bend,scalar,stretchLine,PhaseLinear.center,ey]
    rw [ha] at hh
    exact hh))
  rw [zero_add,PhaseLinear.speed,velocity_y] at he
  exact he

lemma along (y s : ℝ) :
    -deriv (deriv (variation d y)) s + 2 * lower g c y s * variation d y s +
        2 * PhaseLinear.correction d (y,s) * column d y s - g.curvature y * deriv (column d y) s +
        g.curvature y * s * (PhaseLinear.level g c y * (PhaseLinear.level g c y *
          -column d y s)) =
      K₁ d (center y) * (PhaseLinear.level g c y * -column d y s) +
        PhaseLinear.level g c y * step ey (V₁ d) (center y) s := by
  have hp := inside d y
  have hu := axis_line (u_reg d) hp ex s
  have hw := axis_line (w_reg d) hp ex s
  have ha := (axis_line (w_reg d).normal.normal hp ex s).neg
  have hb := (((hu.const_sub (PhaseScale.upper g c (center y) s)).const_mul 2).fun_mul hw)
  have hc := hu.const_mul (2 * upperTerm d (y,s))
  have hd := (axis_line (u_reg d).normal hp ex s).const_mul (g.curvature y)
  have hf := (turn_x (v_reg d) (k_reg d) hp s).const_mul (g.curvature y*s)
  have hl := ((((ha.add hb).add hc).sub hd).add hf)
  have hr := (slow_step (v_reg d) hp (velocity_x d) s).add
    ((turn_x (v_reg d) (l_reg d) hp s).add (turn_x (z_reg d) (k_reg d) hp s))
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [near hp d.geo ex] with r h
    have hh := Built.first_force d h s
    have hm : PhaseUpper.bend g (center y + r • ex) = g.curvature y := by
      simp [PhaseUpper.bend,PhaseLinear.center,ex]
    have hj : bend g (center y + r • ex) s = g.curvature y*s := by
      simp [bend,scalar,stretchLine,hm]
    have hi : B₁ d (center y + r • ex) s = upperTerm d (y,s) := by
      simp [B₁,states,PhaseUpper.state,scalar,PhaseUpper.lift,upperTerm,PhaseLinear.center,ex]
    rw [hm,hj,hi,same_upper] at hh
    exact hh))
  rw [normal_twice (w_reg d) hp,normal_step (u_reg d) hp,zero_smul,add_zero,PhaseLinear.speed,
    velocity_y,top d y,PhaseLinear.value,Pi.sub_apply] at he
  simp only [variation,PhaseLinear.correction,Pi.sub_apply,waveTerm,column] at *
  linear_combination he

theorem forced (y s : ℝ) :
    -deriv (deriv (variation d y)) s +
        (2 * lower g c y s + PhaseLinear.level g c y ^ 2) * variation d y s +
        2 * PhaseLinear.correction d (y,s) * column d y s - g.curvature y * deriv (column d y) s -
        2 * g.curvature y * s * PhaseLinear.level g c y ^ 2 * column d y s +
        2 * PhaseLinear.level g c y * K₁ d (center y) * column d y s = 0 := by
  linear_combination along d y s + PhaseLinear.level g c y * transverse d y s

end Tangential.PhaseProjection
