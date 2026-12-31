module
public import Proofs.EvenGap.Pulse
public import Proofs.Conormal.Strip
public import Proofs.Direction.Existence

/-! Real quadratic forms and the loss of the one moment on a single half-cell. -/
@[expose] public noncomputable section
namespace Tangential.HalfGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap

variable {S : Set Pt} {c : Cells} {W U : Field} {u v : Jet} {d : ℝ}

lemma q_cross (S : Set Pt) (U : Field) (u : Jet) :
    Q S U u = ∫ x in S, cross U u u x := by
  simp only [Q,form,cross,sq,one_mul,mul_assoc]

lemma integrable_cross (hu : Confined S u) (hv : Confined S v) (h : Matched U) :
    IntegrableOn (cross U u v) S := by
  have e : cross U u v = (2:ℝ)⁻¹ •
      (density U (u+v) - density U u - density U v) := by
    ext p
    change _ = _ * (density U (u+v) p - density U u p - density U v p)
    simp only [density,cross,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  rw [e]
  exact ((((hu.add hv).int_density h).sub (hu.int_density h)).sub (hv.int_density h)).smul _

lemma mass_linear (hu : Confined S u) (hv : Confined S v) (a : ℝ) :
    sqMass S (a • u + v).1 =
      a^2 * sqMass S u.1 + 2*a * (∫ x in S, u.1 x * v.1 x) + sqMass S v.1 := by
  have hx : IntegrableOn (fun x => u.1 x * v.1 x) S := hu.1.1.integrable_mul hv.1.1
  rw [sqMass,sqMass,sqMass,← integral_const_mul,← integral_const_mul,
    ← integral_add (hu.1.integrable_mass.const_mul _) (hx.const_mul _)]
  erw [← integral_add ((hu.1.integrable_mass.const_mul _).add (hx.const_mul _)) hv.1.integrable_mass]
  apply integral_congr_ae
  filter_upwards with p
  change (a * u.1 p + v.1 p)^2 = a^2 * u.1 p^2 + 2*a*(u.1 p*v.1 p) + v.1 p^2
  ring

lemma q_linear (hu : Confined S u) (hv : Confined S v) (h : Matched U) (a : ℝ) :
    Q S U (a • u + v) =
      a^2 * Q S U u + 2*a * (∫ x in S, cross U u v x) + Q S U v := by
  have hx := integrable_cross hu hv h
  change _ = a^2 * (∫ x in S, density U u x) + 2*a * (∫ x in S, cross U u v x) +
    (∫ x in S, density U v x)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hu.int_density h).const_mul _) (hx.const_mul _)]
  erw [← integral_add (((hu.int_density h).const_mul _).add (hx.const_mul _)) (hv.int_density h)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [density,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma eliminate (he : EvenGap.Estimate S c W d) (hd : 0 < d) (hk : 0 < moment S W W)
    (hW : Wall.L S (W*W)) (hm : Matched (c.U W))
    (hu : StripTest S u) (hp : 0 < sqMass S u.1) (hq : Q S (c.U W) u = 0)
    (hv : StripTest S v) (ho : (∫ x in S, u.1 x * v.1 x) = 0)
    (hc : (∫ x in S, cross (c.U W) u v x) = 0) :
    d * sqMass S v.1 ≤ Q S (c.U W) v := by
  have hn : moment S W u.1 ≠ 0 := by
    intro hz
    have hh := he u hu
    rw [hq,hz,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    exact (mul_pos (mul_pos hd hp) hk).not_ge hh
  let a := -moment S W v.1 / moment S W u.1
  have hx : moment S W (a • u + v).1 = 0 := by
    have i1 : IntegrableOn (fun x => u.1 x * (W*W) x) S := hu.2.1.1.integrable_mul hW
    have i2 : IntegrableOn (fun x => v.1 x * (W*W) x) S := hv.2.1.1.integrable_mul hW
    change (∫ x in S, (a*u.1 x+v.1 x)*(W*W) x) = 0
    simp only [add_mul,mul_assoc]
    rw [integral_add (i1.const_mul _) i2,integral_const_mul]
    exact (congrArg (· + moment S W v.1) (div_mul_cancel₀ _ hn)).trans (neg_add_cancel _)
  have hh := he _ (Conormal.strip_add (Conormal.strip_scale hu a) hv)
  rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero,
    mass_linear hu.2 hv.2,ho,mul_zero,add_zero,q_linear hu.2 hv.2 hm,hq,hc] at hh
  have hh' := nonpos_of_mul_nonpos_left hh hk
  linarith only [hh',mul_nonneg hd.le (mul_nonneg (sq_nonneg a) hp.le)]

end Tangential.HalfGap

