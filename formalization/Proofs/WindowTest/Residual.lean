module
public import Proofs.WindowTest.Cut

/-! Squaring and integrating the cutoff residual costs at most a constant over the length. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}

open PowerWindow
variable {q : Line} {M T : ℝ}


lemma strip_bound (hT : 0 < T) (he : ∀ p, |f p| ≤ C/T * exp (-1*|p.1|))
    (ho : ∀ p, p.2 ∉ Icc (-T) T → f p = 0) :
    square f ≤ (2 * C^2 * ∫ s : ℝ, exp (-2*|s|))/T := by
  let s := Icc (-T) T
  let u : Line := fun x => (C/T)^2 * exp (-2*|x|)
  let v := s.indicator (fun _ => (1:ℝ))
  have hui : Integrable u := (exp_abs_int two_pos).const_mul _
  have hvi : Integrable v :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hv : ∫ z, v z = T-(-T) := by
    rw [show v = _ from rfl, integral_indicator measurableSet_Icc,setIntegral_const,
      volume_real_Icc,smul_eq_mul,mul_one,max_eq_left (by linarith)]
  refine (integral_mono_of_nonneg (f:=fun p => f p ^ 2)
    (Eventually.of_forall fun p => sq_nonneg _) (hui.mul_prod hvi) ?_).trans_eq ?_
  case refine_2 =>
    rw [integral_prod_mul,hv]
    unfold u
    rw [integral_const_mul]
    field_simp
    ring
  filter_upwards with p
  change f p ^ 2 ≤ u p.1 * v p.2
  by_cases hz : p.2 ∈ s
  · unfold v
    rw [indicator_of_mem hz,mul_one,← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (he p) 2).trans_eq ?_
    rw [mul_pow,← Real.exp_nat_mul]
    unfold u
    push_cast
    ring_nf
  simp [v,hz,ho p hz]

lemma residual_bound (hf : Null V f) (hM : 0 < M)
    (hg : ∀ T ≥ 1, Guard 1 T M (mask 1 T)) :
    ∃ C : ℝ, ∀ T ≥ 1, square (linear V (tensor (mask 1 T) (mask 1 T)*f)) ≤ C/T := by
  obtain ⟨D,hD,hd⟩ := error hf hM
  refine ⟨2 * D^2 * ∫ s : ℝ, exp (-2*|s|),fun T hT => ?_⟩
  have ht := zero_lt_one.trans_le hT
  exact strip_bound ht (hd T ht _ (hg T hT)) fun _ => error_off hf (hg T hT)

end Tangential.WindowTest
