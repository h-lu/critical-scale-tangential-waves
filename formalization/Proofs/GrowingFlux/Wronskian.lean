module
public import Proofs.GrowingFlux.Translation

/-! A conserved pairing for any parameter of the frozen deformation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth

variable {V R U F f : Field} {η : ℝ} {u : Jet} {z : ℝ}

lemma Translation.contract (h : Translation V R U) (hf : MemLp (fun s => f (s,z)) 2) :
    proj R U z * proj (op V R) f z =
      deriv (deriv (proj R U)) z * proj R f z + 2 * deriv (proj R U) z * proj (dy R) f z := by
  have ha := (hf.integrable_mul (h.axis.slice z)).const_mul (deriv (deriv (proj R U)) z)
  have hb := (hf.integrable_mul (h.axis.y.slice z)).const_mul (2 * deriv (proj R U) z)
  unfold proj
  simp only [← integral_const_mul]
  erw [← integral_add ha hb]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change proj R U z * (f (s,z)*op V R (s,z)) =
    deriv (deriv (proj R U)) z * (f (s,z)*R (s,z)) +
    2 * deriv (proj R U) z * (f (s,z)*dy R (s,z))
  linear_combination f (s,z) * h.identity (s,z)

lemma Translation.scalar (h : Translation V R U) (z : ℝ) :
    deriv (deriv (proj R U)) z = proj R U z * proj R (op V R) z := by
  have he := h.contract (h.axis.slice z)
  rw [proj_symm (op V R) R,h.frame.unit,proj_normal h.axis h.frame.unit] at he
  linarith only [he]

def momentum (R : Field) (η : ℝ) (u : Jet) : Line :=
  fun z => coordD u R z - 2 * η * coordM u (dy R) z

lemma momentum_deriv (h : Reduced V R η u) (z : ℝ) :
    HasDerivAt (momentum R η u)
      (η*coordM u (op V R) z + (1-η)*coordM u R z * proj R (op V R) z) z := by
  have ha := ((h.next h.axis).1 z).hasDerivAt
  have hb := ((h.first h.axis.y).1 z).hasDerivAt
  rw [(h.next h.axis).2] at ha
  rw [(h.first h.axis.y).2] at hb
  unfold momentum
  convert ha.sub (hb.const_mul (2*η)) using 1
  simp only [coordA,MovingTest.correction,coordE,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,h.unit,proj_normal h.axis h.unit,proj_symm (op V R) R]
  ring

def bracket (R U : Field) (η : ℝ) (u : Jet) : Line :=
  fun z => proj R U z * momentum R η u z - deriv (proj R U) z * coordM u R z

lemma bracket_deriv (h : Reduced V R η u) (k : Realizes V R η u F) (a : Translation V R U)
    (z : ℝ) : HasDerivAt (bracket R U η u) 0 z := by
  have he := a.contract ((k.sections h).2 z)
  rw [k.projected h (h.axis.operator h.potential),k.projected h h.axis,
    k.projected h h.axis.y,a.scalar] at he
  have ha := ((a.signed.differentiable (by simp)) z).hasDerivAt
  have hc := ((h.first h.axis).1 z).hasDerivAt
  rw [(h.first h.axis).2] at hc
  have ha1 : ContDiff ℝ ∞ (deriv (proj R U)) := a.signed.deriv'
  have hd := (ha1.differentiable (by simp) z).hasDerivAt
  unfold bracket
  convert (ha.mul (momentum_deriv h z)).sub (hd.mul hc) using 1
  simp only [momentum,a.scalar]
  linear_combination -η * he

theorem constant (h : Reduced V R η u) (k : Realizes V R η u F) (a : Translation V R U)
    (x y : ℝ) : bracket R U η u x = bracket R U η u y :=
  is_const_of_deriv_eq_zero (fun z => (bracket_deriv h k a z).differentiableAt)
    (fun z => (bracket_deriv h k a z).deriv) x y

lemma zero_data (h : Reduced V R η u) (k : Realizes V R η u F) (a : Translation V R U)
    (hz : data R F η z = 0) : bracket R U η u = 0 := by
  rw [k.data_eq h] at hz
  have h1 : coordM u R z = 0 := congrArg Prod.fst hz
  have h2 : momentum R η u z = 0 := congrArg Prod.snd hz
  ext t
  rw [constant h k a t z,bracket,h1,h2,mul_zero,mul_zero,sub_zero,Pi.zero_apply]

end Tangential.GrowingFlux

