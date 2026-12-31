module
public import Proofs.PowerAxis.Shift

/-! The scalar amplitude is the projection of the next field against the reciprocal weight. -/
@[expose] public noncomputable section
namespace Tangential.PowerAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}

variable {e : Focus g c}


open ModeScale

def profile (e : Focus g c) (n j : ℕ) : Line :=
  fun z => √e.ρ * e.Z n * e.P n j (atLine e.ρ (e.H n) (e.L n) z)

lemma smooth (e : Focus g c) (n j : ℕ) : ContDiff ℝ ∞ (profile e n j) := by
  have h := ((e.data.chain n).profile j).smooth
  exact contDiff_const.mul (h.comp (show ContDiff ℝ ∞ (atLine e.ρ (e.H n) (e.L n)) by
    unfold atLine; fun_prop))

lemma project_lift (b : Reflection.Setup g h R) (hq : TubeMoment.Scalar g.ell q) (z : ℝ) :
    g.projected h R (LevelPure.lift g h R q) z = q z := by
  rw [LevelPure.lift,← TubeWeak.rep_pair b (hq.test (TubeLap.base b)),
    TubeWeak.factor_out,b.unit,mul_one]

lemma project (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) :
    proj (low e n) (PowerFull.rawY P e n (j+1)) = profile e n j := by
  funext z
  refine (scalar_axis P (e.data.setup n) e.pos (e.L n) (e.Z n) z (e.Y n (j+1))).trans ?_
  rw [(e.data.chain n).scalar,project_lift (e.data.setup n) ((e.data.chain n).profile j)]
  rfl

lemma first (e : Focus g c) (n j : ℕ) (z : ℝ) :
    deriv (profile e n j) z = √e.ρ * e.Z n *
      (deriv (e.P n j) (atLine e.ρ (e.H n) (e.L n) z) * (e.H n / e.ρ)) := by
  have hd := ((e.data.chain n).profile j).smooth.differentiable (by simp)
  exact (((hd _).hasDerivAt.comp z (atLine_deriv e.ρ (e.H n) (e.L n) z)).const_mul _).deriv

lemma second (e : Focus g c) (n j : ℕ) (z : ℝ) :
    deriv (deriv (profile e n j)) z = √e.ρ * e.Z n *
      (deriv (deriv (e.P n j)) (atLine e.ρ (e.H n) (e.L n) z) * (e.H n / e.ρ)^2) := by
  have hd := ((e.data.chain n).profile j).der.smooth.differentiable (by simp)
  rw [funext (first e n j),sq,← mul_assoc (deriv (deriv (e.P n j)) _)]
  exact ((((hd _).hasDerivAt.comp z (atLine_deriv e.ρ (e.H n) (e.L n) z)).mul_const _).const_mul _).deriv

end Tangential.PowerAxis
