module
public import Proofs.Radial.Normalize

/-! A bounded multiplier for comparing two positive products P and Q.
It is supported where Q > P and has derivative with the sign of
P Q' - Q P'. The square removes both internal boundary terms. -/
@[expose] public noncomputable section
namespace Tangential.Sections
open Set Filter MeasureTheory
open scoped Topology

def weight (p q : ℝ) := if p < q then (1-p/q)^2 else 0

lemma weight_nonneg (p q : ℝ) : 0 ≤ weight p q := by
  unfold weight
  split <;> positivity

lemma weight_pos {p q : ℝ} (hq : 0 < q) (h : p < q) : 0 < weight p q := by
  rw [weight,ite_eq_left h]
  exact sq_pos_of_pos (sub_pos.mpr ((div_lt_one hq).mpr h))

lemma weight_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : weight p q ≤ 1 := by
  unfold weight
  split
  · rename_i h
    have hh := (div_lt_one (hp.trans_lt h)).mpr h
    nlinarith [div_nonneg hp hq]
  exact zero_le_one

lemma measurable_weight : Measurable (fun x : Pt => weight x.1 x.2) := by
  unfold weight
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const

def cut (J : Set ℝ) (p q : Line) := J.indicator (fun t => weight (p t) (q t))

variable {p q : Line} {x p' q' : ℝ} {J : Set ℝ}

lemma cut_bounds (J : Set ℝ) (hp : 0 ≤ p x) (hq : 0 ≤ q x) :
    cut J p q x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ J
  · rw [cut,indicator_of_mem h]; exact ⟨weight_nonneg _ _,weight_le hp hq⟩
  rw [cut,indicator_of_notMem h]; exact ⟨le_rfl,zero_le_one⟩

lemma cut_eq_zero (J : Set ℝ) (he : p x = q x) : cut J p q x = 0 := by
  simp [cut,indicator,weight,he]

lemma deriv_cut_zero (J : Set ℝ) (hp : HasDerivAt p p' x) (hq : HasDerivAt q q' x)
    (h : 0 < q x) (he : p x = q x) : HasDerivAt (cut J p q) 0 x := by
  have h1 := ((hp.fun_div hq h.ne').const_sub 1).fun_pow 2
  have h0 : 1 - p x / q x = 0 := by rw [he,div_self h.ne',sub_self]
  have h2 : HasDerivAt (fun t => (1 - p t / q t)^2) 0 x := by
    simpa [h0] using h1
  rw [hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h2.tendsto_slope)
  intro t
  rw [slope_def_field,slope_def_field,cut_eq_zero _ he,h0,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero]
  by_cases ht : t ∈ J
  · rw [cut,indicator_of_mem ht,weight]
    split
    · exact le_rfl
    rw [zero_div,norm_zero]
    exact norm_nonneg _
  rw [cut,indicator_of_notMem ht,zero_div,norm_zero]
  exact norm_nonneg _

lemma deriv_cut (hp : HasDerivAt p p' x) (hq : HasDerivAt q q' x)
    (h : 0 < q x) (hj : p x ≠ q x → J ∈ 𝓝 x ∨ Jᶜ ∈ 𝓝 x) :
    ∃ w, HasDerivAt (cut J p q) w x ∧ 0 ≤ w * (p x*q' - q x*p') := by
  rcases eq_or_ne (p x) (q x) with he|hne
  · exact ⟨0,deriv_cut_zero J hp hq h he,by simp⟩
  rcases hj hne with hm|hm
  · rcases hne.lt_or_gt with ht|ht
    · have hd := ((hp.fun_div hq h.ne').const_sub 1).fun_pow 2
      refine ⟨_,hd.congr_of_eventuallyEq ?_,?_⟩
      · filter_upwards [hm,hp.continuousAt.eventually_lt hq.continuousAt ht] with t hj ht
        simp [cut,hj,weight,ht]
      have hl := sub_pos.mpr ((div_lt_one h).mpr ht)
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      convert div_nonneg (mul_nonneg (mul_pos (by norm_num : (0:ℝ) < 2) hl).le
        (sq_nonneg (p x*q'-q x*p'))) (sq_nonneg (q x)) using 1
      ring
    refine ⟨0,(hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_,by simp⟩
    filter_upwards [hm,hq.continuousAt.eventually_lt hp.continuousAt ht] with t hj ht
    simp [cut,hj,weight,not_lt.mpr ht.le]
  refine ⟨0,(hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_,by simp⟩
  filter_upwards [hm] with t ht
  exact indicator_of_notMem ht _

end Tangential.Sections

