module
public import Proofs.GrowingWeak.Cutoff

/-! Separation of the reflected tensor equation into scalar normal components. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

structure Mode (V p : Line) (a : ℝ) extends Normal V p where
  second : MemLp (deriv (deriv p)) 2
  eq : ∀ s, -deriv (deriv p) s + V s * p s = a*p s

variable {V p q r : Line} {f W : Field} {u : Jet} {v : Double} {c : Cells} {η a : ℝ}

lemma B_horizontal (hv : localForm u) (hp : Mode V p a) (hq : compactLine q) :
    B V u p q = a * testValue u.1 p q + testValue u.2.2 p (deriv q) := by
  have hd : ContDiff ℝ ∞ (tensor (deriv p) q) :=
    (hp.smooth.deriv'.comp contDiff_fst).mul (hq.1.comp contDiff_snd)
  have he := by_parts_x hv hd (of_tensor hp.slope hq) (by
    rw [dx_tensor]; exact of_tensor hp.second hq)
  rw [dx_tensor] at he
  change testValue u.2.1 (deriv p) q = -testValue u.1 (deriv (deriv p)) q at he
  have h : testValue u.1 (V*p) q - testValue u.1 (deriv (deriv p)) q =
      a * testValue u.1 p q := by
    have h1 := (of_tensor hp.potential hq).int (val hv)
    have h2 := (of_tensor hp.second hq).int (val hv)
    unfold testValue
    erw [← integral_sub' h1 h2,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply,Pi.mul_apply,tensor]
    linear_combination u.1 x * q x.2 * hp.eq x.1
  rw [B,he]
  linarith only [h]

lemma B_scalar (hv : localForm u) (hp : Mode V p a) (hq : compactLine q) :
    B V u p q = a * (∫ z, moment u.1 p z * q z) -
      ∫ z, moment u.1 p z * deriv (deriv q) z := by
  have hd : ContDiff ℝ ∞ (tensor p (deriv q)) :=
    (hp.smooth.comp contDiff_fst).mul (hq.der.1.comp contDiff_snd)
  have he := by_parts_y hv hd (of_tensor hp.val hq.der) (by
    rw [dy_tensor]; exact of_tensor hp.val hq.der.der)
  rw [dy_tensor] at he
  change testValue u.2.2 p (deriv q) = -testValue u.1 p (deriv (deriv q)) at he
  rw [B_horizontal hv hp hq,he,(moment_int (val hv) hp.val hq).2,
    (moment_int (val hv) hp.val hq.der.der).2,sub_eq_add_neg]

lemma reflected (h : WeakZero c W (liftLine r) η v) (hr : MemLp r 2) (hp : MemLp p 2) :
    ∀ᵐ z, moment v.2.1 p z = 2 * moment v.1.1 r z * coeff r p - moment v.1.1 p z := by
  have hs : ∀ᵐ z, ∀ᵐ s, v.2.1 (s,z) = reflect (liftLine r) v.1.1 (s,z) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.2.2.1)
  filter_upwards [hs,(val h.1).slices] with z hz hv
  have hi := (hp.integrable_mul hr).const_mul (2 * moment v.1.1 r z)
  have hj := hv.integrable_mul hp
  unfold coeff
  rw [← integral_const_mul]
  erw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [hz] with s he
  change v.2.1 (s,z) * p s = 2 * moment v.1.1 r z * (p s * r s) - v.1.1 (s,z)*p s
  rw [he]
  simp only [reflect,proj,moment,liftLine]
  ring

lemma reflect_B (h : WeakZero c W (liftLine r) η v) (hp : Mode V p a) (hq : compactLine q)
    {b : ℝ} (he : ∀ᵐ z, moment v.2.1 p z = b * moment v.1.1 p z) :
    B V v.2 p q = b * B V v.1 p q := by
  have hh (ψ : Line) : (∫ z, moment v.2.1 p z * ψ z) =
      b * ∫ z, moment v.1.1 p z * ψ z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz,mul_assoc]
  rw [B_scalar h.1 hp hq,B_scalar h.2.1 hp hq,hh,hh]
  ring

end Tangential.GrowingWeak

