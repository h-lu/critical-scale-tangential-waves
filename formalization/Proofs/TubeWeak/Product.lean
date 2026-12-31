module
public import Proofs.TubeWeak.Bilinear

/-! Normal testing against an arbitrary smooth scalar factor and its first two derivatives. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

variable {q : Line} {y : ℝ}

variable {d e : Field}

lemma linear (hg : g.Admissible) (hf : Fiber g h y f) (hr : Fiber g h y r)
    (hd : Fiber g h y d) (he : Fiber g h y e) (a l m : ℝ)
    (ht : ∀ s, φ (y,s) = a*r (y,s) + l*d (y,s) + m*e (y,s)) :
    g.sectionPair h f φ y =
      a*g.sectionPair h f r y + l*g.sectionPair h f d y + m*g.sectionPair h f e y := by
  have hi := (fiber_int hg hf hr).const_mul a
  have hj := (fiber_int hg hf hd).const_mul l
  have hk := (fiber_int hg hf he).const_mul m
  rw [fiber_eq,fiber_eq,fiber_eq,fiber_eq,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add hi hj]
  erw [← integral_add (hi.add hj) hk]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by
    simp only [Pi.add_apply,Reflection.inner,ht]
    ring

def expr (g : Geometry) (h : ℝ) (V f r : Field) (q : Line) :=
  g.projected h (TubeLap.D g h V (liftLine q * r)) f

variable (b : Setup g h R) (hr : TubeLap.Profile g h r) (hV : ContDiffOn ℝ ∞ V g.Ω)
include b hr hV

lemma expand (hq : ContDiff ℝ ∞ q) (hf : L g.Ω f) :
    ∀ᵐ y ∂volume.restrict (H g), expr g h V f r q y =
      -(h^2)*deriv (deriv q) y*g.projected h r f y +
      h*deriv q y*g.projected h (TubeLap.B g h r) f y +
      q y*g.projected h (TubeLap.D g h V r) f y := by
  filter_upwards [b.toTube.fibers hf] with y hy
  exact linear b.geo hy (on_line b hr y) (on_line b (hr.velocity b) y)
    (on_line b (hr.action b hV) y) _ _ _ (fun s => TubeLap.product hq hr.smooth g h V (y,s))

lemma expr_int (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q g.ell) (hf : L g.Ω f) :
    IntegrableOn (expr g h V f r q) (H g) :=
  integrable b hf ((hr.times hq hp).action b hV)

end Tangential.TubeWeak
