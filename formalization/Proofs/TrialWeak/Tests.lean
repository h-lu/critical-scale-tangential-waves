module
public import Proofs.TrialWeak.Bumps

/-! Nonempty variational threshold sets on the line and on the strip. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {f g V : Line}

lemma pair_off {s : ℝ} (hs : s ∉ tsupport f) :
    f s = 0 ∧ deriv f s = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hs,
    image_eq_zero_of_notMem_tsupport (fun h => hs (tsupport_deriv_subset h))⟩

lemma separate (hf : Test f) (hg : Test g) (hv : Continuous V)
    (hs : ∀ s, s ∉ tsupport f ∨ s ∉ tsupport g) (x y : ℝ) :
    lineMass ray (x • pair f + y • pair g) =
      x^2 * lineMass ray (pair f) + y^2 * lineMass ray (pair g) ∧
    lineQ ray V (x • pair f + y • pair g) =
      x^2 * lineQ ray V (pair f) + y^2 * lineQ ray V (pair g) := by
  constructor
  · unfold lineMass
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (hf.domain.1.integrable_sq.const_mul (x^2)) (hg.domain.1.integrable_sq.const_mul (y^2))]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change (x*f s + y*g s)^2 = x^2*f s^2 + y^2*g s^2
    rcases hs s with h|h <;> rw [image_eq_zero_of_notMem_tsupport h] <;> ring
  unfold lineQ
  rw [← integral_const_mul,← integral_const_mul]
  erw [← integral_add ((hf.cost_int hv).const_mul (x^2)) ((hg.cost_int hv).const_mul (y^2))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [cost,pair,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases hs s with h|h <;> rw [(pair_off h).1,(pair_off h).2] <;> ring

lemma combine_strict {a b c d x y t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c < t*a) (hd : d < t*b) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x^2*a+y^2*b ∧ x^2*c+y^2*d < t*(x^2*a+y^2*b) := by
  have hx := mul_nonneg (sq_nonneg x) ha.le
  have hy := mul_nonneg (sq_nonneg y) hb.le
  rcases hxy with h|h
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h) ha) hy,?_⟩
    linarith only [mul_lt_mul_of_pos_left hc (sq_pos_of_ne_zero h),
      mul_le_mul_of_nonneg_left hd.le (sq_nonneg y)]
  refine ⟨add_pos_of_nonneg_of_pos hx (mul_pos (sq_pos_of_ne_zero h) hb),?_⟩
  linarith only [mul_lt_mul_of_pos_left hd (sq_pos_of_ne_zero h),
    mul_le_mul_of_nonneg_left hc.le (sq_nonneg x)]

theorem line_tests (hv : Continuous V) :
    TwoTests (LineDomain ray) (lineMass ray) (lineQ ray V) := by
  let b := pair (sample 2)
  let c := pair (sample 5)
  have hb : 0 < lineMass ray b := sample_pos (by norm_num : (1:ℝ)<2)
  have hc : 0 < lineMass ray c := sample_pos (by norm_num : (1:ℝ)<5)
  have hs (s : ℝ) : s ∉ tsupport (sample 2) ∨ s ∉ tsupport (sample 5) := by
    rw [sample_supp,sample_supp]
    by_contra! h
    linarith only [h.1.2,h.2.1]
  obtain ⟨t,ht⟩ := exists_gt (max (lineQ ray V b / lineMass ray b) (lineQ ray V c / lineMass ray c))
  refine ⟨b,c,t,fun x y hxy => ⟨(sample_test 2).combo (sample_test 5) x y,?_⟩⟩
  obtain ⟨h₁,h₂⟩ := separate (sample_test 2) (sample_test 5) hv hs x y
  unfold b c
  rw [h₁,h₂]
  exact combine_strict hb hc ((div_lt_iff₀ hb).mp (lt_of_le_of_lt (le_max_left ..) ht))
    ((div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right ..) ht)) hxy

lemma Growth.tests {U : Field} (h : Growth U) (k : ℝ) :
    TwoTests (StripTest Trials.strip) (fun v => sqMass Trials.strip v.1) (q k U) :=
  strip_tests h (fun _ => line_tests (by fun_prop)) k

end Tangential.TrialWeak
