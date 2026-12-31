module
public import Proofs.PhaseProjection.Primitive

/-! Projection onto the normalized physical eigenfunction gives the first frequency shift. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

variable (d : PhaseBuild.Built g c A I)

lemma balance (y : ℝ) :
    2 * (∫ s, PhaseLinear.correction d (y,s) * column d y s ^ 2) =
      -(2 * PhaseLinear.level g c y * K₁ d (center y)) * (∫ s, column d y s ^ 2) := by
  have hp := inside d y
  have hu := ((u_reg d).next ex).family
  have hs : Integrable (fun s => column d y s ^ 2) := by
    simp only [sq]
    exact PhaseLine.integrable (hu.mul hu).param hp
  have ht : Integrable (fun s => s * column d y s ^ 2) := by
    simp only [sq]
    exact PhaseLine.integrable (hu.mul hu).position.param hp
  have hd := PhaseLine.integrable (primitive_reg d y).normal.family.param hp
  have he : (∫ s, dn (primitive d y) (center y) s) = 0 :=
    PhaseBracket.integral_zero (primitive_reg d y).family hp
  rw [← integral_const_mul]
  simp_rw [density d y]
  have hi : Integrable (fun s => dn (primitive d y) (center y) s +
      2 * g.curvature y * PhaseLinear.level g c y ^ 2 * (s * column d y s ^ 2)) :=
    hd.add (ht.const_mul _)
  rw [integral_sub hi (hs.const_mul _),
    integral_add hd (ht.const_mul _),he,integral_const_mul,odd,integral_const_mul]
  ring

theorem projection (y : ℝ) :
    (∫ s, PhaseLinear.correction d (y,s) * g.φpath c 1 y s ^ 2) /
      PhaseLinear.level g c y = -K₁ d (center y) := by
  obtain ⟨a,ha,hm⟩ := multiple d y
  have he := balance d y
  simp_rw [hm,mul_pow,mul_left_comm (PhaseLinear.correction d (y,_)) (a^2)] at he
  rw [integral_const_mul,integral_const_mul,unit d y] at he
  apply (div_eq_iff (PhaseLinear.positive d y).ne').mpr
  apply mul_left_cancel₀ (show 2 * a^2 ≠ 0 by positivity)
  linear_combination he

theorem frequency (y : ℝ) :
    (∫ s, PhaseLinear.correction d (y,s) * g.φpath c 1 y s ^ 2) /
      (c.kStar * third (g.κ y)) = -d.coeff.K 1 (1,y,0) := by
  have he : PhaseUpper.toSpeed (center y) = (1,y,0) := by
    simp [PhaseUpper.toSpeed,PhaseScalar.level,PhaseLinear.center,PhaseDisk.act_zero]
  rw [← he,(d.coeff.rep 1).equal _ (inside d y)]
  exact projection d y

end Tangential.PhaseProjection
