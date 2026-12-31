module
public import Proofs.GrowingWeak.Moment

/-! Tensor tests for potentials independent of the tangential variable. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

structure Normal (V p : Line) : Prop where
  smooth : ContDiff ℝ ∞ p
  val : MemLp p 2
  slope : MemLp (deriv p) 2
  potential : MemLp (V*p) 2

def B (V : Line) (u : Jet) (p q : Line) :=
  testValue u.2.1 (deriv p) q + testValue u.2.2 p (deriv q) + testValue u.1 (V*p) q

variable {V p r q : Line} {u : Jet} {v : Double} {f W : Field} {c : Cells} {η : ℝ}

lemma normal_compact (hV : Continuous V) (hp : compactLine p) : Normal V p :=
  ⟨hp.1,hp.1.continuous.memLp_of_hasCompactSupport hp.2,
    hp.der.1.continuous.memLp_of_hasCompactSupport hp.der.2,
    (hV.mul hp.1.continuous).memLp_of_hasCompactSupport hp.2.mul_left⟩

lemma Normal.combine (hp : Normal V p) (hr : Normal V r) (a : ℝ) :
    Normal V (a • p - r) := by
  have hd : deriv (a • p - r) = a • deriv p - deriv r := by
    ext t
    exact ((((hp.smooth.differentiable (by simp)) t).hasDerivAt.const_mul a).sub
      ((hr.smooth.differentiable (by simp)) t).hasDerivAt).deriv
  refine ⟨(hp.smooth.const_smul a).sub hr.smooth,(hp.val.const_smul a).sub hr.val,?_,?_⟩
  · rw [hd]
    exact (hp.slope.const_smul a).sub hr.slope
  rw [mul_sub,mul_smul_comm]
  exact (hp.potential.const_smul a).sub hr.potential

lemma pair_eq (hv : localForm u) (hV : potential c W = liftLine V)
    (hp : Normal V p) (hq : compactLine q) :
    (∫ x, pairing c W u (tensor p q) x) = B V u p q := by
  have h1 := (of_tensor hp.slope hq).int (fst hv)
  have h2 := (of_tensor hp.val hq.der).int (snd hv)
  have h3 := (of_tensor hp.potential hq).int (val hv)
  have h : pairing c W u (tensor p q) =
      u.2.1 * tensor (deriv p) q + u.2.2 * tensor p (deriv q) + u.1 * tensor (V*p) q := by
    ext x
    simp only [pairing,hV,liftLine,dx_tensor,dy_tensor,Pi.add_apply,Pi.mul_apply,tensor]
    ring
  rw [h,integral_add' (h1.add h2) h3,integral_add' h1 h2]
  rfl

lemma combine_val (hf : OnStrips f) (hp : MemLp p 2) (hr : MemLp r 2)
    (hq : compactLine q) (a : ℝ) :
    testValue f (a • p - r) q = a * testValue f p q - testValue f r q := by
  unfold testValue
  rw [← integral_const_mul]
  erw [← integral_sub (((of_tensor hp hq).int hf).const_mul a) ((of_tensor hr hq).int hf)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [tensor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]; ring)

lemma combine_B (hv : localForm u) (hp : Normal V p) (hr : Normal V r)
    (hq : compactLine q) (a : ℝ) :
    B V u (a • p - r) q = a * B V u p q - B V u r q := by
  have hd : deriv (a • p - r) = a • deriv p - deriv r := by
    ext t
    exact ((((hp.smooth.differentiable (by simp)) t).hasDerivAt.const_mul a).sub
      ((hr.smooth.differentiable (by simp)) t).hasDerivAt).deriv
  unfold B
  rw [hd,mul_sub,mul_smul_comm,combine_val (fst hv) hp.slope hr.slope hq,
    combine_val (snd hv) hp.val hr.val hq.der,
    combine_val (val hv) hp.potential hr.potential hq]
  ring

def coeff (r p : Line) := ∫ s, p s*r s

lemma reflect_tensor (r p q : Line) :
    reflect (liftLine r) (tensor p q) = tensor ((2*coeff r p) • r - p) q := by
  ext x
  simp only [reflect,proj,tensor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftLine,coeff,
    mul_right_comm (p _) (q _),integral_mul_const]
  ring

lemma compact_eq (h : WeakZero c W (liftLine r) η v) (hV : potential c W = liftLine V)
    (hr : Normal V r) (hU : Continuous V) (hp : compactLine p) (hq : compactLine q) :
    mean η (B V v.1 p q) (2*coeff r p * B V v.2 r q - B V v.2 p q) = 0 := by
  have ht := tensor_test hp hq
  have he := (h.2.2.2.2 _ ht.1 ht.2.1).2.2
  have hw := normal_compact hU hp
  rw [reflect_tensor,pair_eq h.1 hV hw hq,pair_eq h.2.1 hV (hr.combine hw _) hq,
    combine_B h.2.1 hr hw hq] at he
  exact he

end Tangential.GrowingWeak

