module
public import Proofs.MovingTest.Weighted

/-! A normal cutoff and both derivatives in the distributional equation. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g V : Field} {p : Line} {P : ℕ → Line} {a : ℝ}

lemma cutoff_second_lim : BoundedLimit (fun n => deriv (deriv (cutoff n))) 0 := by
  have hc : ContDiff ℝ ∞ (deriv (patch 1)) := (patch_reg 1).deriv'
  have he (n : ℕ) (s : ℝ) :
      deriv (deriv (cutoff n)) s = deriv (deriv (patch 1)) (rate n*s) * rate n * rate n := by
    rw [funext (cutoff_deriv n)]
    have h := ((((hc.differentiable (by simp)) (rate n*s)).hasDerivAt.comp s
      ((hasDerivAt_id' _).const_mul (rate n))).mul_const (rate n)).deriv
    rw [mul_one] at h
    exact h
  refine ⟨fun n => (cutoff_compact n).der.der.1.continuous,?_,fun s => ?_⟩
  · obtain ⟨C,hC⟩ := (patch_compact one_pos).deriv.deriv.exists_bound_of_continuous (hc.continuous_deriv (by simp))
    refine ⟨C,fun n s => ?_⟩
    change |deriv (deriv (cutoff n)) s| ≤ C
    rw [he,abs_mul,abs_mul,abs_of_pos (rate_pos n)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (rate_pos n).le) (rate_le n)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (rate_le n)).trans (hC _))
  have ht : Tendsto (fun n => rate n*s) atTop (𝓝 0) := by simpa using rate_lim.mul_const s
  simp_rw [he]
  simpa using! ((((hc.continuous_deriv (by simp)).tendsto _).comp ht).mul rate_lim).mul rate_lim

lemma pair_lim (hi : Integrable (g*f)) (hp : BoundedLimit P a) :
    Tendsto (fun n => pair g (liftLine (P n)*f)) atTop (𝓝 (pair g f * a)) := by
  have h := tensor_limit (t:=none) hi.integrableOn hp (BoundedLimit.const 1)
  simp only [region,Measure.restrict_univ,mul_one] at h
  apply h.congr
  intro n
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Pi.mul_apply,tensor,liftLine]; ring)

lemma compact_x (hs : CompactZ f) (hp : compactLine p) : HasCompactSupport (liftLine p*f) := by
  obtain ⟨K,hK,he⟩ := hs
  refine HasCompactSupport.intro (hp.2.isCompact.prod hK) (fun x hx => ?_)
  by_cases hh : x.1 ∈ tsupport p
  · rw [Pi.mul_apply,show f x = 0 from he x.1 x.2 (fun h => hx ⟨hh,h⟩),mul_zero]
  rw [Pi.mul_apply,liftLine,image_eq_zero_of_notMem_tsupport hh,zero_mul]

lemma cut_x (hf : Good f) (hs : CompactZ f) (hp : compactLine p) :
    GrowingWeak.Test (liftLine p*f) :=
  GrowingWeak.Test.compact ((hp.1.continuous.comp continuous_fst).mul hf.smooth.continuous)
    (compact_x hs hp)

lemma op_cut_x (V : Field) (hf : Good f) (hp : compactLine p) :
    op V (liftLine p*f) = liftLine p*op V f -
      (liftLine (deriv (deriv p))*f + (liftLine (deriv p)*dx f + liftLine (deriv p)*dx f)) := by
  ext x
  simp only [op,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,lap_mul (c2 (contDiff_line hp.1)) (c2 hf.smooth),
    lap_line,dx_line,dy_line,Pi.zero_apply]
  ring

lemma op_lim (hg : OnStrips g) (hV : Moderate V) (hf : Good f) (hs : CompactZ f) :
    Tendsto (fun n => pair g (op V (liftLine (cutoff n)*f))) atTop (𝓝 (pair g (op V f))) := by
  have ha := pair_lim (((hf.operator hV).test (hs.operator V)).int hg) cutoff_lim
  have hb := pair_lim ((hf.test hs).int hg) cutoff_second_lim
  have hc := pair_lim ((hf.x.test hs.x).int hg) cutoff_der_lim
  have he := ha.sub (hb.add (hc.add hc))
  simp only [mul_zero,add_zero,sub_zero,mul_one] at he
  apply he.congr
  intro n
  have hp := cutoff_compact n
  have ht := cut_x hf.x hs.x hp.der
  have hu := cut_x hf hs hp.der.der
  rw [op_cut_x V hf hp,pair_sub hg (cut_x (hf.operator hV) (hs.operator _) hp)
    (hu.add (ht.add ht)),pair_add hg hu (ht.add ht),pair_add hg ht ht]

end Tangential.MovingTest

