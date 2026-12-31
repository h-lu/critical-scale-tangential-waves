module
public import Proofs.ScalarIndex.Divide

/-! The symmetric product identity cancels both drift and potential in the scalar form. -/
@[expose] public noncomputable section
namespace Tangential.ScalarIndex
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {T s z : ℝ} {r : Line}


lemma product (hp : Scalar T p) (hq : Scalar T q) : Scalar T (p*q) :=
  ⟨hp.smooth.mul hq.smooth,fun t => congrArg₂ (· * ·) (hp.periodic t) (hq.periodic t)⟩

lemma first (hp : Scalar T p) (hq : Scalar T q) :
    deriv (p*q) = deriv p * q + p * deriv q := by
  funext t
  exact ((hp.smooth.differentiable (by simp) t).hasDerivAt.mul
    (hq.smooth.differentiable (by simp) t).hasDerivAt).deriv

lemma second (hp : Scalar T p) (hq : Scalar T q) (t : ℝ) :
    deriv (deriv (p*q)) t = deriv (deriv p) t * q t + 2*deriv p t * deriv q t +
      p t * deriv (deriv q) t := by
  rw [first hp hq]
  have h₁ := (product hp.der hq).smooth.differentiable (by simp) t
  have h₂ := (product hp hq.der).smooth.differentiable (by simp) t
  erw [(h₁.hasDerivAt.add h₂.hasDerivAt).deriv,first hp.der hq,first hp hq.der]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

lemma identity (b : Setup g h R) (hq : Scalar g.ell q) (hr : Scalar g.ell r)
    {V : Field} (hv : ContDiffOn ℝ ∞ V g.Ω) (t : ℝ) :
    2 * ((q*r) t * LevelPower.op g h V R (q*r) t) -
      (q t * LevelPower.op g h V R (q*r*r) t +
        (q*r*r) t * LevelPower.op g h V R q t) = 2 * (h * q t * deriv r t)^2 := by
  have hp := product hq hr
  rw [LevelPower.split b hp hv,LevelPower.split b (product hp hr) hv,
    LevelPower.split b hq hv,second hp hr,second hq hr,first hp hr,first hq hr]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

end Tangential.ScalarIndex
