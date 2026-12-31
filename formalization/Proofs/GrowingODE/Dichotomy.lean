module
public import Proofs.GrowingODE.Project

/-! Vanishing of higher normal coefficients and exclusion of a one-sided bound on the two lowest modes. -/
@[expose] public noncomputable section
namespace Tangential.GrowingODE
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak

variable {u w : Line} {a k ν : ℝ}

lemma invariant (hu : Scalar a u) (hk : k^2 = a) (t s : ℝ) :
    exp (-k*t) * (deriv u t + k*u t) = exp (-k*s) * (deriv u s + k*u s) := by
  let H := fun z => exp (-k*z) * (deriv u z + k*u z)
  have hd (z : ℝ) : HasDerivAt H 0 z := by
    convert (((hasDerivAt_id' z).const_mul (-k)).exp).fun_mul
      ((hu.2 z).add ((hu.1 z).hasDerivAt.const_mul k)) using 1
    simp only [Pi.add_apply,← hk]
    ring
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) t s

lemma vanish (hu : Scalar a u) (hs : Slow u w) (hk : k^2 = a)
    {l : Filter ℝ} [l.NeBot] (ht : Tendsto (fun z => w z - k*z) l atBot) (t : ℝ) :
    deriv u t + k*u t = 0 := by
  obtain ⟨C,hC,h⟩ := hs
  have hl : Tendsto (fun z => (1+|k|)*C*exp (w z - k*z)) l (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_atBot.comp ht).const_mul ((1+|k|)*C)
  have hb : |exp (-k*t) * (deriv u t + k*u t)| ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards with z
    have h1 : |deriv u z + k*u z| ≤ (1+|k|)*(C*exp (w z)) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      nlinarith only [h z,mul_le_mul_of_nonneg_left (h z) (abs_nonneg k),abs_nonneg (u z),
        mul_nonneg (abs_nonneg k) (abs_nonneg (deriv u z))]
    rw [invariant hu hk t z,abs_mul,abs_of_pos (exp_pos _),sub_eq_add_neg,exp_add,neg_mul]
    exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans_eq (by ring)
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hb)).resolve_left (exp_pos _).ne'

lemma higher_zero (hu : Scalar a u) (hs : Slow u (fun t => ν*|t|))
    (hn : 0 ≤ ν) (ha : ν^2 < a) : u = 0 := by
  have hk := (Real.lt_sqrt hn).mpr ha
  have hp := hn.trans_lt hk
  have he := Real.sq_sqrt (show 0 ≤ a from (sq_nonneg _).trans ha.le)
  have h1 : Tendsto (fun t => ν*|t| - √a*t) atTop atBot := by
    apply (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hk)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [abs_of_nonneg ht,sub_mul]
  have h2 : Tendsto (fun t => ν*|t| - (-√a)*t) atBot atBot := by
    apply ((tendsto_neg_atBot_atTop (G:=ℝ)).const_mul_atTop_of_neg (sub_neg.mpr hk)).congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    rw [abs_of_nonpos ht]
    ring
  ext t
  have h3 := vanish hu hs he h1 t
  have h4 := vanish hu hs ((neg_sq _).trans he) h2 t
  exact (mul_eq_zero.mp (show √a * u t = 0 from by linarith only [h3,h4])).resolve_left hp.ne'

lemma hyperbolic (hu : Scalar a u) (hs : Slow u (fun t => ν*t))
    (hn : 0 < ν) (h0 : 0 < a) (ha : a < ν^2) : u = 0 := by
  have hp := Real.sqrt_pos.mpr h0
  have hk := (Real.sqrt_lt' hn).mpr ha
  have he := Real.sq_sqrt h0.le
  have hh (k : ℝ) (hk : k < ν) : Tendsto (fun t => ν*t - k*t) atBot atBot := by
    simpa only [Function.comp_def,id_eq,sub_mul] using
      ((tendsto_const_mul_atBot_of_pos (f:=id) (sub_pos.mpr hk)).mpr tendsto_id)
  ext t
  have h3 := vanish hu hs he (hh _ hk) t
  have h4 := vanish hu hs ((neg_sq _).trans he) (hh _ (by linarith)) t
  exact (mul_eq_zero.mp (show √a * u t = 0 from by linarith only [h3,h4])).resolve_left hp.ne'

lemma elliptic (hu : Scalar a u) (hs : Slow u (fun t => ν*t)) (hn : 0 < ν)
    (ha : a < 0) : u = 0 := by
  let H := fun t => deriv u t ^ 2 - a * u t^2
  have hd (t : ℝ) : HasDerivAt H 0 t := by
    convert ((hu.2 t).fun_pow 2).sub (((hu.1 t).hasDerivAt.fun_pow 2).const_mul a) using 1
    simp
    ring
  obtain ⟨C,_,hh⟩ := hs
  have hl : Tendsto (fun t => C*exp (ν*t)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (f:=id) hn).mpr tendsto_id)).const_mul C
  have h1 : Tendsto u atBot (𝓝 0) := squeeze_zero_norm (fun t => by
    rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hh t)) hl
  have h2 : Tendsto (deriv u) atBot (𝓝 0) := squeeze_zero_norm (fun t => by
    rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hh t)) hl
  have h3 : Tendsto H atBot (𝓝 0) := by simpa [H] using (h2.pow 2).sub ((h1.pow 2).const_mul a)
  ext t
  have he : H t = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr
    (is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) t)) h3
  unfold H at he
  by_contra hn'
  have hh' := mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero (show u t ≠ 0 from hn'))
  linarith only [hh',he,sq_nonneg (deriv u t)]

end Tangential.GrowingODE

