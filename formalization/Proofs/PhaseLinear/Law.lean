module
public import Proofs.PhaseLinear.Input

/-! The order-one equations with the actual first variation of curvature and upper potential. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLinear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseScale PhaseLaw PhasePoly PhaseStep PhaseBuild
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v w z a B b f : Data}
  {k l : Point → ℝ} {D M W V R : ℝ → Data} {K : ℝ → Point → ℝ}

lemma normal_bend (hu : Regular g c u) (hw : Regular g c w) (hp : p ∈ band g c) (s : ℝ) :
    dn (bend g * dn u + dn w) p s =
      PhaseUpper.bend g p * dn u p s + bend g p s * dn (dn u) p s + dn (dn w) p s := by
  have ha : HasDerivAt (bend g p) (PhaseUpper.bend g p) s := by
    simpa only [mul_one] using! (hasDerivAt_id' s).const_mul (PhaseUpper.bend g p)
  exact ((ha.mul (hu.family.d.normal p hp s)).add (hw.family.d.normal p hp s)).deriv

namespace Built
variable (d : PhaseBuild.Built g c A I)

def U := d.coeff.u 0
def W₁ := d.coeff.u 1
def V₀ := d.coeff.v 0
def V₁ := d.coeff.v 1
def K₀ := d.coeff.k 0
def K₁ := d.coeff.k 1
def B₁ := states d 1

lemma u_reg : Regular g c (U d) := d.coeff.regular d.act d.geo 0
lemma w_reg : Regular g c (W₁ d) := d.coeff.regular d.act d.geo 1
lemma v_reg : Regular g c (V₀ d) := d.coeff.momentum d.act d.geo 0
lemma z_reg : Regular g c (V₁ d) := d.coeff.momentum d.act d.geo 1
lemma k_reg : Freq g c (K₀ d) := d.coeff.speed d.act d.geo 0
lemma l_reg : Freq g c (K₁ d) := d.coeff.speed d.act d.geo 1

lemma velocity : V₀ d = scalar (K₀ d) * theta (U d) := by
  rw [V₀,U,K₀,d.coeff.expansion.profile,d.coeff.expansion.speed,d.coeff.expansion.momentum]
  rfl

lemma momentum (hp : p ∈ band g c) (s : ℝ) :
    potential (PhaseScale.upper g c) (U d) p s - dn (dn (U d)) p s =
      K₀ d p * theta (V₀ d) p s := by
  have he := congrFun (first_force d.coeff.b d.act d.geo hp) s
  rw [U,K₀,V₀,d.coeff.expansion.profile,d.coeff.expansion.speed,d.coeff.expansion.momentum]
  rw [PhaseLaw.force,one_mul,one_mul,PhaseLaw.drift,zero_smul,zero_add] at he
  exact sub_eq_zero.mp he

lemma first_gap (hp : p ∈ band g c) (s : ℝ) :
    bend g p s * V₀ d p s + V₁ d p s =
      slowD (U d) p s + (K₁ d p * theta (U d) p s + K₀ d p * theta (W₁ d) p s) := by
  obtain ⟨E,R,J,h⟩ := (d.coeff.expansion.good 1).order
  have hh := gap (metric d.geo c) (rate d) (positions d) (velocities d) h.gap
  exact sub_eq_zero.mp (congrFun (hh hp) s)

lemma first_force (hp : p ∈ band g c) (s : ℝ) :
    -dn (dn (W₁ d)) p s + 2 * (PhaseScale.upper g c p s - U d p s) * W₁ d p s +
      2 * B₁ d p s * U d p s - PhaseUpper.bend g p * dn (U d) p s +
      bend g p s * (K₀ d p * theta (V₀ d) p s) =
      slowD (V₀ d) p s + (K₁ d p * theta (V₀ d) p s + K₀ d p * theta (V₁ d) p s) := by
  obtain ⟨E,R,J,h⟩ := (d.coeff.expansion.good 1).order
  have hh := force (metric d.geo c) (state d) (rate d) (positions d) (velocities d) h.force
  have he : variation (bend g) (PhaseScale.upper g c) (B₁ d) (U d) (W₁ d) p s =
      slowD (V₀ d) p s + (K₁ d p * theta (V₀ d) p s + K₀ d p * theta (V₁ d) p s) :=
    sub_eq_zero.mp (congrFun (hh hp) s)
  rw [← he,← momentum d hp s]
  simp only [variation,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    normal_bend (u_reg d) (w_reg d) hp]
  ring

end Built

end Tangential.PhaseLinear
