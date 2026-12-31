module
public import Proofs.Direction.Wave
public import Proofs.Tail.Normal

/-! One-sided slope estimates for bounded solutions of the projected equation. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {p q g : Line} {a μ C : ℝ}

lemma slope_lower (hm : 0 < μ) (hp : ∀ z, HasDerivAt p (q z) z)
    (hq : ∀ z, HasDerivAt q (g z) z) (hb : ∀ z, |q z + μ*p z| ≤ C)
    (hg : ∀ z, a ≤ z → g z ≤ μ^2*p z) : 0 ≤ q a + μ*p a := by
  let H := fun t => exp (-μ*t) * (q t + μ*p t)
  have hd (t : ℝ) : HasDerivAt H (exp (-μ*t)*(g t-μ^2*p t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-μ)).exp).fun_mul
      ((hq t).add ((hp t).const_mul μ)) using 1
    simp only [Pi.add_apply]
    ring
  have hf : Differentiable ℝ H := fun z => (hd z).differentiableAt
  have ha := antitoneOn_of_deriv_nonpos (convex_Ici a) hf.continuous.continuousOn
    hf.differentiableOn (fun t ht => (hd t).deriv.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hg t (interior_subset ht)))))
  have hl : Tendsto (fun t => exp (-μ*t) * (-C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,zero_mul] using
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))).mul_const (-C)
  have he : 0 ≤ H a := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop a] with t ht
    exact (mul_le_mul_of_nonneg_left (abs_le.mp (hb t)).1 (exp_pos _).le).trans
      (ha self_mem_Ici ht ht)
  exact nonneg_of_mul_nonneg_right he (exp_pos _)

lemma slope_upper (hm : 0 < μ) (hp : ∀ z, HasDerivAt p (q z) z)
    (hq : ∀ z, HasDerivAt q (g z) z) (hb : ∀ z, |q z + μ*p z| ≤ C)
    (hg : ∀ z, a ≤ z → μ^2*p z ≤ g z) : q a + μ*p a ≤ 0 := by
  have he := slope_lower (p := -p) (q := -q) (g := -g) (a:=a) (C:=C) hm
    (fun t => (hp t).neg) (fun t => (hq t).neg)
    (fun t => by simpa only [Pi.neg_apply,mul_neg,← neg_add,abs_neg] using hb t)
    (fun t ht => by simpa using hg t ht)
  simpa only [Pi.neg_apply,mul_neg,← neg_add,neg_nonneg] using he

lemma log_growth (hp : ∀ z, HasDerivAt p (q z) z) (hq : ∀ z, q z ≤ μ*p z)
    {x y : ℝ} (hxy : x ≤ y) : p y ≤ exp (μ*(y-x))*p x := by
  let H := fun t => exp (-μ*t) * p t
  have hd (t : ℝ) : HasDerivAt H (exp (-μ*t)*(q t-μ*p t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-μ)).exp).fun_mul (hp t) using 1
    ring
  have hf : Differentiable ℝ H := fun z => (hd z).differentiableAt
  have ha := antitone_of_deriv_nonpos hf (fun t => (hd t).deriv.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hq t))))
  have hh : exp (-μ*y)*p y ≤ exp (-μ*x)*p x := ha hxy
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),← mul_assoc,← exp_add] at hh
  exact hh.trans_eq (by ring_nf)

end Tangential.Deformation

