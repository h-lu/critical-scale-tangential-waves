module
public import Proofs.GrowthGap.Integrate

/-! An angular partition of unity controls the energy cost of localization. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {θ q : Line} {W R f : Field} {c : Cells} {d : ℝ}

def inside (θ q : Line) : Line := fun z => cos (θ z)*q z
def outside (θ q : Line) : Line := fun z => sin (θ z)*q z

lemma pieces (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q) :
    compactLine (inside θ q) ∧ compactLine (outside θ q) :=
  ⟨⟨hθ.cos.mul hq.1,hq.2.mul_left⟩,⟨hθ.sin.mul hq.1,hq.2.mul_left⟩⟩

lemma split_sq (θ q : Line) (z t : ℝ) :
    (inside θ q z*t)^2 + (outside θ q z*t)^2 = (q z*t)^2 := by
  unfold inside outside
  linear_combination (q z*t)^2 * cos_sq_add_sin_sq (θ z)

lemma in_der (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q) (z : ℝ) :
    deriv (inside θ q) z =
      -sin (θ z)*deriv θ z*q z + cos (θ z)*deriv q z :=
  (((hθ.differentiable (by simp) z).hasDerivAt.cos).mul
    (hq.1.differentiable (by simp) z).hasDerivAt).deriv

lemma out_der (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q) (z : ℝ) :
    deriv (outside θ q) z =
      cos (θ z)*deriv θ z*q z + sin (θ z)*deriv q z :=
  (((hθ.differentiable (by simp) z).hasDerivAt.sin).mul
    (hq.1.differentiable (by simp) z).hasDerivAt).deriv

lemma density (hf : Regular f) (p : compactLine q) (V : Field) (x : Pt) :
    E V (jet (transverse q*f)) x =
      (q x.2*dx f x)^2 + (deriv q x.2*f x + q x.2*dy f x)^2 + V x*(q x.2*f x)^2 := by
  have hh := hf.smooth.differentiable (by simp)
  rw [E,jet,dx_cut hh p,dy_cut hh p]
  rfl

lemma split_E (hf : Regular f) (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q)
    (V : Field) (x : Pt) :
    E V (jet (transverse (inside θ q)*f)) x + E V (jet (transverse (outside θ q)*f)) x =
      E V (jet (transverse q*f)) x + (deriv θ x.2)^2*(transverse q*f) x^2 := by
  obtain ⟨h1,h2⟩ := pieces hθ hq
  rw [density hf h1,density hf h2,density hf hq,in_der hθ hq,out_der hθ hq]
  simp only [Pi.mul_apply,transverse,inside,outside]
  linear_combination ((q x.2*dx f x)^2 + (deriv q x.2*f x + q x.2*dy f x)^2 +
    V x*(q x.2*f x)^2 + (deriv θ x.2*q x.2*f x)^2) * cos_sq_add_sin_sq (θ x.2)

lemma split_Q (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hf : Regular f) (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q) (hd : ∀ z, deriv θ z^2 ≤ d) :
    frozenQ c W (jet (transverse (inside θ q)*f)) + frozenQ c W (jet (transverse (outside θ q)*f)) ≤
      frozenQ c W (jet (transverse q*f)) + d*sqMass univ (transverse q*f) := by
  obtain ⟨h1,h2⟩ := pieces hθ hq
  have hi := plane_int hc hw (hf.cut h1)
  have hj := plane_int hc hw (hf.cut h2)
  have hk := plane_int hc hw (hf.cut hq)
  have hl := (GrowingSmooth.cut_mem hf.val hq).integrable_sq.const_mul d
  rw [plane_E,plane_E,plane_E,sqMass,Measure.restrict_univ,← integral_const_mul,
    ← integral_add hi hj,← integral_add hk hl]
  refine integral_mono (hi.add hj) (hk.add hl) fun x => ?_
  rw [split_E hf hθ hq]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)) _

end Tangential.GrowthGap

