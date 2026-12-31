module
public import Proofs.Limit.Index

/-! Passing the sharp variational comparison to actual strip functions.
No convergence of the form norms of projections is assumed. -/
public noncomputable section
namespace Tangential.Galerkin
open Set MeasureTheory Filter
open scoped Topology
variable {c : Cells} {T : ℝ} {f g W : Field} {v : Jet}
  {F : ℕ → Field} {s : ℕ → Finset Index} {b : Frame c T}

lemma cubic_diff (hf : L2Cell (some T) f) (hg : L2Cell (some T) g)
    (hf2 : L2Cell (some T) (f*f)) (hg2 : L2Cell (some T) (g*g)) :
    |cubic T f - cubic T g| ≤ 2*N T (f-g)*(N T (f*f)+N T (g*g)) := by
  have h0 := (hf.sub hg).integrable_mul (hf2.add hg2)
  have h1 (x : Pt) : |(f*f) x*f x - (g*g) x*g x| ≤
      2*|(f-g) x * (f*f+g*g) x| := by
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    rw [show f x*f x*f x - g x*g x*g x =
      (f x-g x)*(f x*f x+f x*g x+g x*g x) by ring,abs_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      rw [abs_of_nonneg (by nlinarith [sq_nonneg (f x+g x)] :
        0 ≤ f x*f x+f x*g x+g x*g x),abs_of_nonneg (by nlinarith : 0 ≤ f x*f x+g x*g x)]
      nlinarith [sq_nonneg (f x-g x)]) (abs_nonneg _)
  have hi := hf2.integrable_mul hf
  have hj := hg2.integrable_mul hg
  have h2 := integral_mono (hi.sub hj).abs (h0.abs.const_mul 2) h1
  have hr : StripTrace.mass (some T) ((f-g)*(f*f+g*g)) ≤ N T (f-g)*(N T (f*f)+N T (g*g)) :=
    (StripTrace.mass_product (hf.sub hg) (hf2.add hg2)).trans
      (mul_le_mul_of_nonneg_left (massNorm_add hf2 hg2) (massNorm_nonneg _ _))
  rw [integral_const_mul] at h2
  change |(∫ x in region (some T), (f*f*f) x) - ∫ x in region (some T), (g*g*g) x| ≤ _
  rw [← integral_sub' hi hj,← Real.norm_eq_abs,mul_assoc 2]
  exact (norm_integral_le_integral_norm _).trans (by
    simp only [Real.norm_eq_abs]
    exact h2.trans (mul_le_mul_of_nonneg_left hr zero_le_two))

lemma Frame.project_cubic (b : Frame c T) (hs : Tendsto s atTop atTop)
    (hv : CellForm (some T) v) (h2 : L2Cell (some T) (v.1*v.1)) :
    Tendsto (fun n => cubic T (b.proj (s n) v.1)) atTop (𝓝 (cubic T v.1)) := by
  have hm := b.project_limit hs hv.l2
  let D := (T⁻¹+2)*cellQ (some T) (liftLine c.upper) v
  have ht := b.pos
  have hh (n : ℕ) : |cubic T (b.proj (s n) v.1) - cubic T v.1| ≤
      2*N T (b.proj (s n) v.1-v.1)*(D+N T (v.1*v.1)) := by
    have hp := (b.regular_proj (s n) v.1).base
    obtain ⟨hi,he⟩ := StripTrace.fourth b.lines hp.diff hp.form
    have hl : N T (b.proj (s n) v.1 * b.proj (s n) v.1) ≤ D :=
      he.trans (mul_le_mul_of_nonneg_left (b.proj_energy (s n) hv) (by positivity : 0 ≤ T⁻¹+2))
    exact (cubic_diff hp.l2 hv.l2 hi h2).trans
      (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) (mul_nonneg zero_le_two (massNorm_nonneg _ _)))
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  apply squeeze_zero (fun n => abs_nonneg _) hh
  simpa only [mul_zero,zero_mul] using (hm.diff.const_mul 2).mul_const (D+N T (v.1*v.1))

lemma Maximizers.optimal (h : Maximizers b s F f) (hv : CellForm (some T) v)
    (h2 : L2Cell (some T) (v.1*v.1)) :
    cubic T (rescaled T f) * cubic T v.1^2 ≤ cellQ (some T) (liftLine c.upper) v ^ 3 := by
  rw [h.cubic_value,inv_pow,inv_mul_le_iff₀ (pow_pos h.positive _)]
  refine le_of_tendsto_of_tendsto ((b.project_cubic h.cofinal hv h2).pow 2)
    ((h.convergence.pow 2).mul_const _) (Eventually.of_forall fun n => ?_)
  exact ((h.best n).optimal (g := b.proj (s n) v.1) ⟨_,rfl⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (nonneg b.lines (b.regular_proj (s n) v.1).base.form) (b.proj_energy _ hv) _) (sq_nonneg _))

end Tangential.Galerkin

