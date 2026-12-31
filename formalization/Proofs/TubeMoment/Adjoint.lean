module
public import Proofs.TubeMoment.Scalar

/-! The adjoint identity for smooth periodic scalar tests. -/
@[expose] public noncomputable section
namespace Tangential.TubeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak PeriodicWeak MovingTest

variable {T h : ℝ} {q p m l d : Line}

namespace Scalar

lemma int (hp : Scalar T p) (hq : Scalar T q) :
    IntegrableOn (fun y => p y * q y) (Ico 0 T) :=
  ((hp.smooth.continuous.mul hq.smooth.continuous).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ico_subset_Icc_self

lemma end_eq (hq : Scalar T q) : q T = q 0 := by simpa only [zero_add] using hq.periodic 0

lemma ibp (ht : 0 < T) (hq : Scalar T q) (hp : Scalar T p) :
    (∫ y in Ico 0 T, deriv q y * p y) = -(∫ y in Ico 0 T, q y * deriv p y) := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=T) (u:=q) (v:=p) (u':=deriv q) (v':=deriv p)
    hq.smooth.continuous.continuousOn hp.smooth.continuous.continuousOn
    (fun x _ => (hq.smooth.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hp.smooth.differentiable (by simp) x).hasDerivAt)
    (hq.der.smooth.continuous.intervalIntegrable _ _)
    (hp.der.smooth.continuous.intervalIntegrable _ _)
  rw [hq.end_eq,hp.end_eq,sub_self,zero_sub,intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le ht.le] at he
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,he,neg_neg]

lemma ibp2 (ht : 0 < T) (hq : Scalar T q) (hp : Scalar T p) :
    (∫ y in Ico 0 T, deriv (deriv q) y * p y) = ∫ y in Ico 0 T, q y * deriv (deriv p) y := by
  rw [ibp ht hq.der hp,ibp ht hq hp.der,neg_neg]

end Scalar

def dual (h : ℝ) (m l d : Line) : Line :=
  (-(h^2)) • deriv (deriv m) - h • deriv l + d

lemma dual_reg (hm : Scalar T m) (hl : Scalar T l) (hd : Scalar T d) (h : ℝ) :
    Scalar T (dual h m l d) :=
  ((hm.der.der.smul (-(h^2))).sub (hl.der.smul h)).add hd

lemma adjoint (ht : 0 < T) (hm : Scalar T m) (hl : Scalar T l) (hd : Scalar T d)
    (hq : Scalar T q) (h : ℝ) :
    (∫ y in Ico 0 T, -(h^2)*deriv (deriv q) y * m y + h*deriv q y * l y + q y * d y) =
      ∫ y in Ico 0 T, q y * dual h m l d y := by
  have hi := (hq.der.der.int hm).const_mul (-(h^2))
  have hj := (hq.der.int hl).const_mul h
  have hk := (hq.int hm.der.der).const_mul (-(h^2))
  have hh := (hq.int hl.der).const_mul h
  simp only [mul_assoc]
  erw [integral_add (hi.add hj) (hq.int hd),integral_add hi hj,
    integral_const_mul,integral_const_mul,hq.ibp2 ht hm,hq.ibp ht hl,
    mul_neg,← sub_eq_add_neg,← integral_const_mul,← integral_const_mul,← integral_sub hk hh,
    ← integral_add (hk.sub hh) (hq.int hd)]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by
    simp only [Pi.sub_apply,dual,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

end Tangential.TubeMoment
