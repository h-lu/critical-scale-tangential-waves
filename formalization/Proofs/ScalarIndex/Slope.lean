module
public import Proofs.ScalarRow.Saturate

/-! Smooth divided differences at the base point using the existing parameter integral. -/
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


def slope (p : Line) (s z : ℝ) := ∫ t in (0:ℝ)..1, deriv p (s+t*(z-s))

lemma slope_smooth (hp : Scalar T p) (s : ℝ) : ContDiff ℝ ∞ (slope p s) := by
  let F : Field := fun x => deriv p x.2
  have hf : ContDiff ℝ ∞ F := hp.der.smooth.comp contDiff_snd
  have he : slope p s = fun z => Deformation.average s 0 F (0,z) := by
    funext z
    simp only [slope,Deformation.average,F,pow_zero,one_mul]
  rw [he]
  exact (average_smooth s 0 hf).comp (contDiff_const.prodMk contDiff_id)

lemma center (p : Line) (s : ℝ) : slope p s s = deriv p s := by simp [slope]

lemma factor (hp : Scalar T p) (s z : ℝ) :
    (z-s) * slope p s z = p z - p s := by
  let f := fun t => p (s+t*(z-s))
  let d := fun t => (z-s)*deriv p (s+t*(z-s))
  have hh (t : ℝ) : HasDerivAt f (d t) t := by
    have ha : HasDerivAt (fun a => s+a*(z-s)) (z-s) t := by
      simpa using ((hasDerivAt_id' t).mul_const (z-s)).const_add s
    unfold d
    rw [mul_comm]
    exact (hp.smooth.differentiable (by simp) _).hasDerivAt.comp t ha
  have hd : Continuous d := continuous_const.mul (hp.der.smooth.continuous.comp
    (show Continuous (fun t : ℝ => s+t*(z-s)) by fun_prop))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hd.intervalIntegrable 0 1)
  simpa [slope,intervalIntegral.integral_const_mul,d,f] using he

end Tangential.ScalarIndex
