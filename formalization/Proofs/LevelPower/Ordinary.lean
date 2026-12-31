module
public import Proofs.LevelPower.Scalar

/-! Pointwise scalar differential equation with the physical mass on the right. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

open TubeMoment
variable {q p : Line} {V r : Field} (b : Setup g h R)

lemma detect {T : ℝ} (hT : 0 < T) (hp : Scalar T p) (hq : Scalar T q)
    (he : ∀ r, Scalar T r →
      (∫ z in Ico 0 T, r z*p z) = d * ∫ z in Ico 0 T, r z*q z) :
    p = d • q := by
  let v := p-d • q
  have hv : Scalar T v := hp.sub (hq.smul d)
  have hi : IntegrableOn (fun z => v z * p z) (Ico 0 T) :=
    (hv.smooth.continuous.mul hp.smooth.continuous).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hj : IntegrableOn (fun z => d*(v z * q z)) (Ico 0 T) :=
    ((hv.smooth.continuous.mul hq.smooth.continuous).integrableOn_Icc.mono_set Ico_subset_Icc_self
      ).const_mul _
  have hz : (∫ z in Ico 0 T, v z ^ 2) = 0 := by
    have he' (z) : v z ^ 2 = v z * p z - d*(v z * q z) := by
      change (p z - d*q z)^2 = (p z - d*q z)*p z - d*((p z - d*q z)*q z)
      ring
    simp_rw [he']
    rw [integral_sub hi hj,integral_const_mul,he v hv,sub_self]
  have ht := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (v z))
    ((hv.smooth.continuous.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)).mp hz
  have ha : v =ᵐ[volume] 0 :=
    extend_ae hT (P:=fun z => v z = 0) (fun z => congrArg (· = 0) (hv.periodic z))
      (ht.mono fun _ h => sq_eq_zero_iff.mp h)
  exact sub_eq_zero.mp ((hv.smooth.continuous.ae_eq_iff_eq volume continuous_zero).mp ha)

def drift (g : Geometry) (h : ℝ) (R : Field) := g.sectionPair h R (TubeLap.B g h R)
def potential (g : Geometry) (h : ℝ) (V R : Field) := g.sectionPair h R (TubeLap.D g h V R)

include b

lemma split (hq : Scalar g.ell q) (hv : ContDiffOn ℝ ∞ V g.Ω) (z : ℝ) :
    op g h V R q z = -(h^2)*deriv (deriv q) z + h*deriv q z*drift g h R z +
      q z*potential g h V R z := by
  have hr := TubeLap.base b
  have he := TubeWeak.linear b.geo (b.fiber z) (b.fiber z)
    (TubeWeak.on_line b (hr.velocity b) z) (TubeWeak.on_line b (hr.action b hv) z)
    (-(h^2)*deriv (deriv q) z) (h*deriv q z) (q z)
    (φ:=TubeLap.D g h V (liftLine q*R)) (fun s => TubeLap.product hq.smooth hr.smooth g h V (z,s))
  rw [b.unit,mul_one] at he
  exact he

lemma ordinary (hx : Rep x (jet (lift g h R q))) (hy : Rep y (jet f))
    (hf : ContDiffOn ℝ ∞ f g.Ω) (hq : Scalar g.ell q) (he : Stationary b S k d x y) (z : ℝ) :
    -(h^2)*deriv (deriv q) z + h*deriv q z*drift g h R z + q z*potential g h (TubeWeak.pot g h u (-k)) R z =
      d * g.projected h (weight g h R) f z := by
  have hv : ContDiffOn ℝ ∞ (TubeWeak.pot g h u (-k)) g.Ω :=
    (S.smooth.mono subset_closure).sub contDiffOn_const
  have hh := detect b.geo.length (smooth_op b hq hv) (smooth_rhs b hf)
    (fun _ hp => weak b hx hy hq he hp)
  rw [← split b hq hv,hh]
  rfl

end Tangential.LevelPower
