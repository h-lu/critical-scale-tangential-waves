module
public import Proofs.Decay.Weight

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {g : Geometry} {h : ℝ}

def profile (h t : ℝ) := Real.exp (-R 1 (t/h))
def first (h t : ℝ) := profile h t * (-slope 1 (t/h) / h)
def second (h t : ℝ) :=
  profile h t * (slope 1 (t/h)^2 - 1/R 1 (t/h)^3) / h^2

lemma profile_diff (h t : ℝ) : HasDerivAt (profile h) (first h t) t := by
  convert! ((R_der one_pos _).comp t ((hasDerivAt_id' t).div_const h)).neg.exp using 1
  simp only [profile,first,Pi.neg_apply,Function.comp_apply]
  ring

lemma profile_second (h t : ℝ) : HasDerivAt (first h) (second h t) t := by
  convert! (profile_diff h t).mul ((round_second one_pos h t).neg.div_const h) using 1
  simp only [first,second,one_pow,Pi.neg_apply]
  ring

lemma profile_smooth (h : ℝ) : ContDiff ℝ ∞ (profile h) :=
  ((R_smooth one_pos).comp (contDiff_id.div_const h)).neg.exp

lemma profile_pos (h t : ℝ) : 0 < profile h t := Real.exp_pos _

lemma normal_comp {S : Set Pt} (d : Domain S) {u : Field} (hc : Classical S u)
    (hn : Neumann S u) (h : ℝ) : Neumann S (profile h ∘ u) := by
  intro x hx f hf
  have he := (profile_diff h (u x)).comp_hasFDerivWithinAt x
    (hc.1.differentiableOn (by simp) _ hx.1).hasFDerivWithinAt
  rw [he.fderivWithin (d.unique _ hx.1),smul_apply,hn _ hx _ hf,smul_zero]

lemma profile_bound {t : ℝ} (hh : 0 < h) (hu : h ≤ 1) {p q : ℝ} (hq : 0 ≤ q) :
    h^2 * (second h t * q + first h t * p) ≤ (|p| + |q|)*profile h t := by
  have ht := slope_le one_pos (t/h)
  have he : slope 1 (t/h)^2 - 1/R 1 (t/h)^3 ≤ 1 := by
    refine le_trans (sub_le_self _ (by have := R_pos one_pos (t/h);positivity)) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  have hp : -(h * slope 1 (t/h) * p) ≤ |p| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hh]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right hh.le ht).trans hu)
  calc
    _ = (-(h * slope 1 (t/h) * p) + (slope 1 (t/h)^2 - 1/R 1 (t/h)^3)*q)*profile h t := by
      unfold first second
      field_simp
      ring
    _ ≤ _ := by
      rw [abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_right (add_le_add hp (mul_le_of_le_one_left hq he))
        (profile_pos _ _).le

end Tangential.Wall.Decay
