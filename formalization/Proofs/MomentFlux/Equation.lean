module
public import Proofs.MomentFlux.Estimate

/-! The periodic flux equation, its mean, and an absolute integral bound for the derivative. -/
@[expose] public noncomputable section
namespace Tangential.MomentFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize TubeMoment
open scoped RealInnerProductSpace

variable {h T t s C : ℝ} {m l d p q r : Line} {M L D : ℕ → Line} {Y : ℕ → ℝ}


def flux (h : ℝ) (m l : Line) := h^2 • deriv m + h • l

def ODE (h : ℝ) (m l d : Line) :=
  ∀ t, h^2 * deriv (deriv m) t + h * deriv l t = d t

lemma flux_scalar (hm : Scalar T m) (hl : Scalar T l) (h : ℝ) :
    Scalar T (flux h m l) :=
  (hm.der.smul _).add (hl.smul _)

lemma flux_der (hm : Scalar T m) (hl : Scalar T l) (he : ODE h m l d) :
    deriv (flux h m l) = d := by
  funext t
  rw [← he t]
  exact (((hm.der.smooth.differentiable (by simp) t).hasDerivAt.const_mul (h^2)).add
    ((hl.smooth.differentiable (by simp) t).hasDerivAt.const_mul h)).deriv

lemma mean_zero (hm : Scalar T m) (hT : 0 < T) :
    (∫ y in Ico 0 T, deriv m y) = 0 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun y _ => (hm.smooth.differentiable (by simp) y).hasDerivAt)
    (hm.der.smooth.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hT.le,← integral_Ico_eq_integral_Ioc,
    show m T = m 0 by simpa only [zero_add] using hm.periodic 0,sub_self] at hi
  exact hi

lemma flux_bound (hm : Scalar T m) (hl : Scalar T l) (he : ODE h m l d)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    |flux h m l t| ≤ amount T d + |h| * amount T l / T := by
  have hz := bound hT (flux_scalar hm hl h) ht
  rw [flux_der hm hl he] at hz
  have hh : (∫ y in Ico 0 T, flux h m l y) = h * ∫ y in Ico 0 T, l y := by
    simp only [flux,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [integral_add ((integrate hm.der).const_mul _) ((integrate hl).const_mul _),
      integral_const_mul,mean_zero hm hT,mul_zero,zero_add,integral_const_mul]
  rw [hh,abs_mul] at hz
  exact hz.trans (by gcongr; exact abs_integral_le_integral_abs ..)

lemma slope_bound (hm : Scalar T m) (hl : Scalar T l) (he : ODE h m l d)
    (hT : 0 < T) (hh : 0 < h) :
    amount T (deriv m) ≤
      (T * (amount T d + |h| * amount T l / T) + |h| * amount T l) / h^2 := by
  have hx := triangle (flux_scalar hm hl h) (hl.smul (-h))
  have hid : flux h m l + (-h) • l = h^2 • deriv m := by unfold flux; module
  rw [hid,multiple,multiple,abs_neg,abs_of_nonneg (sq_nonneg h)] at hx
  rw [le_div_iff₀ (sq_pos_of_pos hh),mul_comm]
  exact hx.trans (add_le_add_left (integral_bound (flux_scalar hm hl h) hT
    (fun _ ht => flux_bound hm hl he hT ht)) _)

end Tangential.MomentFlux
