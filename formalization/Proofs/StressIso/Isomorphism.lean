module
public import Proofs.StressIso.Comparison

/-! Two-sided estimates with the sum norm of the R2 statement. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {c : Cells} {T k : ℝ}

lemma from_product (p : ℝ × H T) {a C : ℝ} (hC : 0 ≤ C) (ha : a ≤ C * ‖p.2‖) :
    a + |p.1| ≤ (C+1)*‖p‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs,add_mul,one_mul]
  exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left (le_max_right ..) hC)) (le_max_left ..)

lemma to_product (p : ℝ × H T) {a C : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ a)
    (ha : ‖p.2‖ ≤ C * a) : ‖p‖ ≤ (C+1)*(a+|p.1|) := by
  rw [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  constructor <;> nlinarith only [hC,hn,ha,abs_nonneg p.1,mul_nonneg hC hn,
    mul_nonneg hC (abs_nonneg p.1)]

lemma linear_norms {L : (ℝ × H T) →L[ℝ] (ℝ × H T)} (hl : IsUnit L) :
    ∃ D : ℝ, 0 < D ∧ ∀ p, ‖L p‖ ≤ D * ‖p‖ ∧ ‖p‖ ≤ D * ‖L p‖ := by
  let u := ContinuousLinearEquiv.ofUnit hl.unit
  let D := ‖L‖ + ‖u.symm.toContinuousLinearMap‖ + 1
  refine ⟨D,by unfold D; positivity,fun p => ⟨?_,?_⟩⟩
  · refine (L.le_opNorm p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg p))
    unfold D; linarith [norm_nonneg u.symm.toContinuousLinearMap]
  have hh := u.symm.toContinuousLinearMap.le_opNorm (u p)
  rw [ContinuousLinearEquiv.coe_coe,u.symm_apply_apply] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (show ‖u.symm.toContinuousLinearMap‖ ≤ D by
    unfold D; linarith [norm_nonneg L]) (norm_nonneg _))

lemma combine {p q : ℝ × H T} {a r C D E : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E) (ha : 0 ≤ a)
    (hp : ‖p.2‖ ≤ C * a) (hq : r ≤ E * ‖q.2‖) (h : ‖q‖ ≤ D * ‖p‖) :
    r + |q.1| ≤ (E+1)*D*(C+1)*(a+|p.1|) := by
  rw [mul_assoc _ (C+1),mul_assoc (E+1)]
  exact (from_product q he hq).trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (to_product p hc ha hp) hd)) (by positivity))

theorem isomorphism (b : Frame c T) (w : D T) (hw : AxisOrbit c w.val T) :
    StressIso c.upper (angleChange w.val T) T := by
  let k := tau/T
  have hs : Scale T k := ⟨div_pos tau_pos b.pos,div_mul_cancel₀ _ b.pos.ne'⟩
  obtain ⟨C,hc,hC⟩ := estimates b hs
  obtain ⟨D,hd,hD⟩ := linear_norms (unit b w hw)
  let E := Real.sqrt k⁻¹
  have he : 0 < E := Real.sqrt_pos.mpr (inv_pos.mpr hs.pos)
  let B := max ((E⁻¹+1)*D*(C+1)) ((C+1)*D*(E+1))
  refine ⟨B,lt_max_of_lt_left (by positivity),?_,fun _ => surj b w hs hw⟩
  intro v hv hev d f r
  obtain ⟨x,hx⟩ := solve b hs hv
  obtain ⟨h₁,h₂⟩ := hC v x hv hx
  let q := linear b w (d,x)
  obtain ⟨hr,hf⟩ := exact_map b w hs hw hv hev hx d
  have hq : ‖q.2‖ = E * N tau f := hf.norm hs
  have hr' : q.1 = r := hr
  have hi : N tau f ≤ E⁻¹ * ‖q.2‖ := by rw [hq,inv_mul_cancel_left₀ he.ne']
  have hn := massNorm_nonneg Ang f
  obtain ⟨h₃,h₄⟩ := hD (d,x)
  refine ⟨hf.mem hs,?_,?_⟩
  · rw [← hr']
    exact (combine (p:=(d,x)) (q:=q) hc.le hd.le (inv_pos.mpr he).le (graphNorm_nonneg v)
      h₂ hi h₃).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
        (add_nonneg (graphNorm_nonneg _) (abs_nonneg _)))
  rw [← hr']
  exact (combine (p:=q) (q:=(d,x)) he.le hd.le hc.le hn hq.le h₁ h₄).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg hn (abs_nonneg _)))

end Tangential.StressGraph
