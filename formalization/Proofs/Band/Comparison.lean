module
public import Proofs.Band.Gauge

/-! Form error for the bounded angular change, with a uniform
potential lower bound. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist
open scoped InnerProductSpace
variable {T k β B : ℝ} {v : CField} {f : CJet} {U : Field}

def cost (B k : ℝ) := (1+B)*k+k^2

lemma shift_cost (hk : 0 ≤ k) (u v : ℂ) :
    ‖u - k * Complex.I * v‖^2 ≤ (1+k)*‖u‖^2+(k+k^2)*‖v‖^2 := by
  have he := norm_sub_le u (k * Complex.I * v)
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hk] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by
    linarith only [mul_nonneg hk (sq_nonneg (‖u‖-‖v‖))])

lemma density_cost (hk : 0 ≤ k) (f : CJet) (p : Pt) (hb : -B ≤ 2*U p) :
    pairing U (back k f) (back k f) p ≤
      (1+k)*pairing U f f p + cost B k * dot f.1 f.1 p := by
  simp only [pairing,back,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,dot_sq,Pi.sub_apply,norm_mul,norm_χ,one_mul,cost]
  linarith only [shift_cost hk (f.2.2 p) (f.1 p),mul_nonneg hk (sq_nonneg ‖f.2.1 p‖),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hk (sq_nonneg ‖f.1 p‖))]

lemma gauge_bound (hk : 0 ≤ k) (hf : TwistDomain T β f)
    (hg : TwistDomain T 0 (back k f)) (hu : Matched U) (hb : ∀ p, -B ≤ 2*U p) :
    twistQ T U (back k f) ≤ (1+k)*twistQ T U f + cost B k * twistMass T f := by
  have hm : twistMass T f = ∫ p in slab T, dot f.1 f.1 p := by
    rw [integral_dot hf.l2 hf.l2,pair_self,pair_self]
    rfl
  rw [← E_self hu hg,← E_self hu hf,hm,E,E,← integral_const_mul,← integral_const_mul,
    ← integral_add ((pairing_int hu hf hf).const_mul _) ((dot_int hf.l2 hf.l2).const_mul _)]
  apply integral_mono (pairing_int hu hg hg)
    (((pairing_int hu hf hf).const_mul _).add ((dot_int hf.l2 hf.l2).const_mul _))
  exact fun p => density_cost hk f p (hb p)

lemma moment_positive {c : Cells} {W : Field} (hw : Variational c.upper T W)
    (hf : TwistDomain T 0 f) (hr : pair (some T) (reJet f).1 (W*W) = 0)
    (hi : pair (some T) (imJet f).1 (W*W) = 0) :
    0 ≤ twistQ T (c.U W) f := by
  obtain ⟨hg,hh⟩ := integer_form (show IntegerTwist 0 from ⟨0,by simp⟩) hf
  have aux (v : Jet) (hv : CellForm (some T) v) (h : pair (some T) v.1 (W*W) = 0) :
      0 ≤ cellQ (some T) (c.U W) v := by
    have he := hw.second v hv
    rw [h,zero_pow (by decide : 2 ≠ 0),add_zero] at he
    exact nonneg_of_mul_nonneg_right he hw.pos
  exact add_nonneg (aux _ hg hr) (aux _ hh hi)

end Tangential.Band
