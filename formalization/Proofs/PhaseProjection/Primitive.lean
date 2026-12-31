module
public import Proofs.PhaseProjection.Mode

/-! Green's identity with the first derivative contribution included in the boundary term. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

def boundary (u v : Data) (M : ℝ) :=
  u * dn v - v * dn u + (M/2) • (u*u)

lemma boundary_reg (hu : Regular g c u) (hv : Regular g c v) (M : ℝ) :
    Regular g c (boundary u v M) :=
  ((hu.mul hv.normal).sub (hv.mul hu.normal)).add ((hu.mul hu).smul _)

lemma boundary_diff (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c)
    (M s : ℝ) : dn (boundary u v M) p s =
      u p s * deriv (deriv (v p)) s - v p s * deriv (deriv (u p)) s +
        M * u p s * deriv (u p) s := by
  have ha := hu.family.normal _ hp s
  have hb := hv.family.normal _ hp s
  have hc := hu.normal.family.normal _ hp s
  have hd := hv.normal.family.normal _ hp s
  have he := ((ha.mul hd).sub (hb.mul hc)).add ((ha.mul ha).const_mul (M/2))
  change deriv (u p * dn v p - v p * dn u p + (fun z => M/2 * (u p * u p) z)) s = _
  rw [he.deriv]
  simp only [dn]
  ring

variable (d : PhaseBuild.Built g c A I)

def primitive (y : ℝ) := boundary (step ex (U d)) (step ex (W₁ d)) (g.curvature y)

lemma primitive_reg (y : ℝ) : Regular g c (primitive d y) :=
  boundary_reg ((u_reg d).next ex) ((w_reg d).next ex) _

lemma density (y s : ℝ) :
    2 * (PhaseLinear.correction d (y,s) * column d y s ^ 2) =
      dn (primitive d y) (center y) s +
        2 * g.curvature y * PhaseLinear.level g c y ^ 2 * (s * column d y s ^ 2) -
        2 * PhaseLinear.level g c y * K₁ d (center y) * column d y s ^ 2 := by
  rw [primitive,boundary_diff ((u_reg d).next ex) ((w_reg d).next ex) (inside d y)]
  have he := forced d y s
  have hf := equation d y s
  unfold column variation at *
  linear_combination step ex (U d) (center y) s * he - step ex (W₁ d) (center y) s * hf

lemma odd (y : ℝ) : (∫ s : ℝ, s * column d y s ^ 2) = 0 := by
  have hi := integral_neg_eq_self (μ := (volume : Measure ℝ)) (fun s => s * column d y s ^ 2)
  simp only [even,neg_mul,integral_neg] at hi
  exact eq_zero_of_neg_eq hi

end Tangential.PhaseProjection
