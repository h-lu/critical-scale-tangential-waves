module
public import Proofs.TwistTest.Jump

/-! Two frequencies with the same multiplier separate the jumps at the crest and the trough. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate
open Twist

variable {c : Cells} {T β k : ℝ} {W Z : Field}

lemma adjacent (ht : 0 < T) (hk : Twisted T β (χ k)) :
    Twisted T β (χ (k + tau/T)) ∧ ph (k + tau/T) (T/2) = -ph k (T/2) := by
  have hm : multiplier 1 = 1 := integer_iff.mp ⟨1,by simp⟩
  have hx : tau/T*T = tau*1 := by rw [div_mul_cancel₀ _ ht.ne',mul_one]
  constructor
  · intro s z
    rw [χ_mul,χ_mul,hk s z,χ_shift hx,hm,one_mul,mul_assoc]
  · have he : tau/T*(T/2) = Real.pi := by
      rw [← mul_div_assoc,hx,tau]; ring
    rw [ph,ph,χ_mul,show χ (tau/T) (0,T/2) = -1 from by
      simp only [χ,he,Complex.exp_pi_mul_I],mul_neg_one]

lemma matching (h : Ends.Facts c W T) (hz : UnitFrame W Z) {z : Fin 2 → ℂ}
    (hn : ∀ w, Fixed T β Z w → H T (c.U W) (combination T β W z) w = 0) :
    z 0 = z 1 ∧ z 1 * conj (multiplier β) = z 0 := by
  let k := tau*β/T
  have hk : Twisted T β (χ k) := χ_shift (div_mul_cancel₀ _ h.wave.2.1.ne')
  obtain ⟨hk',he⟩ := adjacent h.wave.2.1 hk
  have h1 := hn _ (probe_fixed h.lines h.wave hz hk)
  have h2 := hn _ (probe_fixed h.lines h.wave hz hk')
  rw [combined h hz hk] at h1
  rw [combined h hz hk',he,map_neg] at h2
  have hd : (z 0 - z 1) * slope W Z (T/2) * conj (ph k (T/2)) = 0 := by
    linear_combination h1 / 2 - h2 / 2
  have ht := Complex.ofReal_ne_zero.mpr (slope_ne hz.toFrame h.trough)
  have hs := Complex.ofReal_ne_zero.mpr (slope_ne hz.toFrame h.crest)
  have hp : conj (ph k (T/2)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (χ_ne k (0,T/2))
  rw [hd,zero_add] at h1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hp)).resolve_right ht),
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hs)⟩

lemma paired (h : Ends.Facts c W T) (hz : UnitFrame W Z) {z : Fin 2 → ℂ}
    (hn : z 0 ≠ z 1 ∨ (¬ IntegerTwist β ∧ z ≠ 0)) :
    ∃ w, Fixed T β Z w ∧ H T (c.U W) (combination T β W z) w ≠ 0 := by
  by_contra! hh
  obtain ⟨h0,h1⟩ := matching h hz hh
  rcases hn with hd|⟨hi,hz'⟩
  · exact hd h0
  rw [h0] at h1
  have hx : z 1 ≠ 0 := fun he => hz' (funext fun i => by
    fin_cases i
    · exact h0.trans he
    · exact he)
  have he : conj (multiplier β) = 1 := mul_left_cancel₀ hx (h1.trans (mul_one _).symm)
  apply hi
  rw [integer_iff]
  simpa using congrArg (starRingEnd ℂ) he

lemma first_negative (h : Ends.Facts c W T) (hz : UnitFrame W Z) (β : ℝ) :
    ∃ u, Fixed T β Z u ∧ twistQ T (c.U W) u < 0 := by
  let z : Fin 2 → ℂ := ![1,0]
  have hd : z 0 ≠ z 1 := one_ne_zero
  obtain ⟨w,hw,he⟩ := paired (β:=β) h hz (Or.inl hd)
  have hv := fixed h hz β z
  obtain ⟨a,ha⟩ := make_neg h.matched hv.dom hw.dom (isotropic h β z) he
  exact ⟨_,(hv.smul hz a).add hw hz,ha⟩

lemma second_negative (h : Ends.Facts c W T) (hz : UnitFrame W Z) {η : ℝ}
    (hη : η ∈ Icc (0:ℝ) 1) (hi : ¬ IntegerTwist β) :
    Directions ℂ (Below (twistD T β Z) (cMass T) (complexQ T (c.U W) η) 0) 2 := by
  obtain ⟨u,hu,h1⟩ := first_negative h hz β
  obtain ⟨z,hz',he⟩ := excess (ι:=Fin 1) (d:=2) (by decide)
    (fun i _ => H T (c.U W) (twistedTrial T β W i) u)
  have ho : H T (c.U W) (combination T β W z) u = 0 := by
    rw [linear h β z hu.dom]
    simpa only [Fin.sum_univ_two] using he 0
  obtain ⟨w,hw,hp⟩ := paired h hz (Or.inr ⟨hi,hz'⟩)
  obtain ⟨y,hy,h2,ho'⟩ := orthogonal_step h.matched hz hu (fixed h hz β z) hw h1
    (isotropic h β z) ho hp
  exact neg_two h.matched hz hη hu hy h1 h2 ho'

end Tangential.TwistTest

