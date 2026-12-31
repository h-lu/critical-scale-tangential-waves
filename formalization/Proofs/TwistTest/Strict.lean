module
public import Proofs.TwistTest.Polar

/-! Turning a zero-energy vector into a strict negative direction within the subspace fixed by the reflection. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate

variable {T β η : ℝ} {U W Z : Field} {v w u : CJet}

def Fixed (T β : ℝ) (Z : Field) (v : CJet) := twistD T β Z (v,v)

lemma Fixed.dom (h : Fixed T β Z v) : TwistDomain T β v := h.1
lemma Fixed.add (h : Fixed T β Z v) (g : Fixed T β Z w) (hz : UnitFrame W Z) :
    Fixed T β Z (v+w) := twist_add hz h g
lemma Fixed.smul (h : Fixed T β Z v) (hz : UnitFrame W Z) (a : ℂ) :
    Fixed T β Z (a • v) := twist_scalar hz h a

lemma diag_q (T : ℝ) (U : Field) (η : ℝ) (v : CJet) :
    complexQ T U η (v,v) = twistQ T U v := mean_self _ _

lemma Fixed.neg (h : Fixed T β Z v) (hu : Matched U) (hz : UnitFrame W Z)
    (hη : η ∈ Icc (0:ℝ) 1) (hv : twistQ T U v < 0) :
    Directions ℂ (Below (twistD T β Z) (cMass T) (complexQ T U η) 0) 1 :=
  (complex_laws hz hu T β hη).neg_dir (v:=(v,v)) h ((diag_q ..).trans_lt hv)

lemma make_neg (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w)
    (h0 : twistQ T U v = 0) (he : H T U v w ≠ 0) :
    ∃ a : ℂ, twistQ T U (a • v + w) < 0 := by
  let a := ((-1 - twistQ T U w:ℝ):ℂ) / 2 / H T U v w
  refine ⟨a,?_⟩
  have hh : 2 * (a * H T U v w).re = -1 - twistQ T U w := by
    unfold a
    rw [div_mul_cancel₀ _ he,← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.ofReal_re]
    ring
  rw [add_q hu (hv.smul _) hw,H_scale hu hv hw,form_smul hu hv,h0,mul_zero]
  linarith only [hh]

lemma orthogonal_step (hu : Matched U) (hz : UnitFrame W Z)
    (hu' : Fixed T β Z u) (hv : Fixed T β Z v) (hw : Fixed T β Z w)
    (h1 : twistQ T U u < 0) (h0 : twistQ T U v = 0) (ho : H T U v u = 0)
    (he : H T U v w ≠ 0) :
    ∃ y, Fixed T β Z y ∧ twistQ T U y < 0 ∧ H T U y u = 0 := by
  have hn : H T U u u ≠ 0 := (H_self hu hu'.dom).trans_ne (Complex.ofReal_ne_zero.mpr h1.ne)
  let z := -H T U w u / H T U u u
  have hx := hw.add (hu'.smul hz z) hz
  have hx' : H T U (w+z • u) u = 0 := by
    rw [H_add hu hw.dom (hu'.dom.smul _) hu'.dom,H_scale hu hu'.dom hu'.dom,
      div_mul_cancel₀ _ hn,add_neg_cancel]
  have he' : H T U v (w+z • u) ≠ 0 := by
    rw [H_plus hu hw.dom (hu'.dom.smul _) hv.dom,H_right hu hv.dom hu'.dom,ho,mul_zero,add_zero]
    exact he
  obtain ⟨a,ha⟩ := make_neg hu hv.dom hx.dom h0 he'
  refine ⟨_,(hv.smul hz a).add hx hz,ha,?_⟩
  rw [H_add hu (hv.dom.smul a) hx.dom hu'.dom,H_scale hu hv.dom hu'.dom,ho,mul_zero,zero_add,hx']

lemma neg_two (hu : Matched U) (hz : UnitFrame W Z) (hη : η ∈ Icc (0:ℝ) 1)
    (hu' : Fixed T β Z u) (hv : Fixed T β Z v) (h1 : twistQ T U u < 0)
    (h2 : twistQ T U v < 0) (ho : H T U v u = 0) :
    Directions ℂ (Below (twistD T β Z) (cMass T) (complexQ T U η) 0) 2 := by
  refine ⟨![(v,v),(u,u)],fun z h => ?_⟩
  rw [Fin.sum_univ_two]
  have he : twistQ T U (z 0 • v + z 1 • u) < 0 := by
    rw [add_q hu (hv.dom.smul _) (hu'.dom.smul _),H_scale hu hv.dom (hu'.dom.smul _),
      H_right hu hv.dom hu'.dom,ho,mul_zero,mul_zero,Complex.zero_re,mul_zero,add_zero,
      form_smul hu hv.dom,form_smul hu hu'.dom]
    by_cases h0 : z 0 = 0
    · have h1' : z 1 ≠ 0 := fun hz => h (funext fun i => by fin_cases i <;> assumption)
      rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1')) h1
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)) h2)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1.le)
  have hx := (hv.smul hz (z 0)).add (hu'.smul hz (z 1)) hz
  exact (complex_laws hz hu T β hη).neg hx ((diag_q ..).trans_lt he)

end Tangential.TwistTest

