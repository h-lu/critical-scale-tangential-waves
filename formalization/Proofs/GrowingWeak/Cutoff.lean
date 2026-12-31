module
public import Proofs.GrowingWeak.Pair

/-! Normal cutoff limits for the weak equation, including the derivative of the cutoff and the reflected test. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {P : ℕ → Line} {a : ℝ} {V p q r : Line} {f W : Field} {u : Jet}
  {v : Double} {c : Cells} {η : ℝ}

lemma value_lim (hf : OnStrips f) (hp : MemLp p 2) (hq : compactLine q)
    (hl : BoundedLimit P a) :
    Tendsto (fun n => testValue f (P n * p) q) atTop (𝓝 (testValue f p q * a)) := by
  have h := tensor_limit (t:=none) ((of_tensor hp hq).int hf).integrableOn hl
    (BoundedLimit.const 1)
  simp only [region,Measure.restrict_univ,mul_one] at h
  apply h.congr
  intro n
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Pi.mul_apply,tensor]; ring)

lemma coeff_lim (hr : MemLp r 2) (hp : MemLp p 2) :
    Tendsto (fun n => coeff r (cutoff n*p)) atTop (𝓝 (coeff r p)) := by
  have hi := hp.integrable_mul hr
  obtain ⟨C,hC⟩ := cutoff_lim.2.1
  refine tendsto_integral_of_dominated_convergence (fun s => C * |p s * r s|) ?_
    (hi.abs.const_mul C) ?_ ?_
  · exact fun n => ((cutoff_lim.1 n).aestronglyMeasurable.mul hp.aestronglyMeasurable).mul
      hr.aestronglyMeasurable
  · intro n
    filter_upwards with s
    rw [Pi.mul_apply,mul_assoc,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hC n s) (abs_nonneg _)
  filter_upwards with s
  simpa only [Pi.mul_apply,one_mul] using ((cutoff_lim.2.2 s).mul_const (p s)).mul_const (r s)

lemma bdd_mul (h : BoundedLimit P a) (hp : MemLp p 2) (n : ℕ) : MemLp (P n*p) 2 := by
  obtain ⟨C,hC⟩ := h.2.1
  apply (hp.const_mul C).of_le ((h.1 n).aestronglyMeasurable.mul hp.aestronglyMeasurable)
  filter_upwards with s
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC n s).trans (le_abs_self C)) (abs_nonneg _)

lemma deriv_cut (hf : OnStrips f) (hp : Normal V p) (hq : compactLine q) (n : ℕ) :
    testValue f (deriv (cutoff n * p)) q =
      testValue f (deriv (cutoff n) * p) q + testValue f (cutoff n * deriv p) q := by
  have hd : deriv (cutoff n * p) = deriv (cutoff n) * p + cutoff n * deriv p := by
    ext s
    exact ((((cutoff_compact n).1.differentiable (by simp) s).hasDerivAt).mul
      ((hp.smooth.differentiable (by simp) s).hasDerivAt)).deriv
  have h1 := (of_tensor (bdd_mul cutoff_der_lim hp.val n) hq).int hf
  have h2 := (of_tensor (bdd_mul cutoff_lim hp.slope n) hq).int hf
  rw [hd]
  unfold testValue
  erw [← integral_add' h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Pi.add_apply,Pi.mul_apply,tensor]; ring)

lemma B_lim (hv : localForm u) (hp : Normal V p) (hq : compactLine q) :
    Tendsto (fun n => B V u (cutoff n*p) q) atTop (𝓝 (B V u p q)) := by
  have h1 := (value_lim (fst hv) hp.val hq cutoff_der_lim).add
    (value_lim (fst hv) hp.slope hq cutoff_lim)
  have hh := (h1.add (value_lim (snd hv) hp.val hq.der cutoff_lim)).add
    (value_lim (val hv) hp.potential hq cutoff_lim)
  simp only [mul_zero,zero_add,mul_one] at hh
  apply hh.congr
  intro n
  rw [B,deriv_cut (fst hv) hp hq,mul_left_comm V]

theorem equation (h : WeakZero c W (liftLine r) η v) (hV : potential c W = liftLine V)
    (hr : Normal V r) (hU : Continuous V) (hp : Normal V p) (hq : compactLine q) :
    mean η (B V v.1 p q) (2*coeff r p * B V v.2 r q - B V v.2 p q) = 0 := by
  have h1 := B_lim h.1 hp hq
  have h2 := (((coeff_lim hr.val hp.val).const_mul 2).mul_const (B V v.2 r q)).sub (B_lim h.2.1 hp hq)
  apply tendsto_nhds_unique ((h1.const_mul ((1+η)/2)).add (h2.const_mul ((1-η)/2)))
  apply tendsto_const_nhds.congr
  intro n
  exact (compact_eq h hV hr hU (p:=cutoff n*p)
    ⟨(cutoff_compact n).1.mul hp.smooth,(cutoff_compact n).2.mul_right⟩ hq).symm

end Tangential.GrowingWeak

