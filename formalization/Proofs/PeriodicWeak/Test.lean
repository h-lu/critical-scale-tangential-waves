module
public import Proofs.PeriodicWeak.Integrals

/-! The second order moment equation on the cover against compactly supported line tests. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

structure Datum (T : ℝ) (p : Line) : Prop where
  per : Function.Periodic p T
  int : IntegrableOn p (Ico 0 T)

def J (m q : Line) := ∫ y, q y * m y

lemma int (hf : LocallyIntegrable f volume) (hq : compactLine q) :
    Integrable (fun y => q y * f y) :=
  hf.integrable_smul_left_of_hasCompactSupport hq.1.continuous hq.2

namespace Datum
variable (hf : Datum T f)
include hf

lemma loc (ht : 0 < T) : LocallyIntegrable f volume := locally ht hf.per hf.int

lemma pair (ht : 0 < T) (hq : compactLine q) :
    (∫ y in Ico 0 T, fold T q y * f y) = J f q := by
  have hh : HasCompactSupport (fun y => q y * f y) := hq.2.mul_right
  refine Eq.trans ?_ (whole ht (PeriodicWeak.int (hf.loc ht) hq) hh)
  apply setIntegral_congr_fun measurableSet_Ico
  intro y _
  simp only [fold,hf.per.zsmul _ y,tsum_mul_right]

lemma test (ht : 0 < T) (hq : compactLine q) (a : ℝ) :
    IntegrableOn (fun y => a * (fold T q y * f y)) (Ico 0 T) :=
  (IntegrableOn.continuousOn_mul_of_subset (smooth ht hq.1 hq.2).continuous.continuousOn
    hf.int isCompact_Icc measurableSet_Ico Ico_subset_Icc_self).const_mul _

lemma mix {r : Line} (hr : Datum T r) (η : ℝ) : Datum T (TubeWeak.mix η f r) :=
  ⟨fun y => congrArg₂ (Deformation.mean η) (hf.per y) (hr.per y),
    (hf.int.const_mul _).add (hr.int.const_mul _)⟩

end Datum

def WeakEquation (h : ℝ) (m l d : Line) :=
  ∀ q, compactLine q → -(h^2) * J m (deriv (deriv q)) + h * J l (deriv q) + J d q = 0

lemma to_cover (ht : 0 < T) (hm : Datum T m) (hl : Datum T l) (hd : Datum T d)
    (he : TubeWeak.equation T h m l d) : WeakEquation h m l d := by
  intro q hq
  have ha := he _ (smooth ht hq.1 hq.2) (periodic T q)
  rw [derivative ht hq.1 hq.2,derivative ht hq.der.1 hq.der.2] at ha
  have hi := hm.test ht hq.der.der (-(h^2))
  have hj := hl.test ht hq.der h
  have hk : IntegrableOn (fun y => fold T q y * d y) (Ico 0 T) := by
    simpa only [one_mul] using hd.test ht hq 1
  simp only [mul_assoc] at ha
  erw [integral_add (hi.add hj) hk,integral_add hi hj,integral_const_mul,integral_const_mul,
    hm.pair ht hq.der.der,hl.pair ht hq.der,hd.pair ht hq] at ha
  exact ha

end Tangential.PeriodicWeak
