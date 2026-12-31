module
public import Proofs.NeumannGap.Cut

/-! Integration by parts at a zero and at the free endpoint of the ray. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {f : Line} {a b : ℝ}

lemma parts (h : Regular f) (hz : Boundary f a) (φ : Test) (ht : tsupport φ.1 ⊆ ray) :
    (∫ x in Ioi a, deriv f x * φ.1 x) = -(∫ x in Ioi a, f x * deriv φ.1 x) := by
  have h1 : Integrable (fun x => deriv f x * φ.1 x) :=
    (h.d2.continuous.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.mul_left
  have h2 : Integrable (fun x => f x * deriv φ.1 x) :=
    (h.diff.continuous.mul (φ.2.1.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      φ.2.2.deriv.mul_left
  have he : f a * φ.1 a = 0 := by
    rcases hz with ha|ha
    · rw [ha,zero_mul]
    rw [ha,image_eq_zero_of_notMem_tsupport (fun hh => (lt_irrefl (0:ℝ)) (ht hh)),mul_zero]
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=a) (f:=fun x => f x * φ.1 x)
    (f':=fun x => deriv f x * φ.1 x + f x * deriv φ.1 x)
    (fun x _ => (h.diff x).hasDerivAt.mul (φ.2.1.differentiable (by simp) x).hasDerivAt)
    (h1.add h2).integrableOn (by simpa only [mul_comm] using test_limit φ f)
  rw [integral_add h1.integrableOn h2.integrableOn,he,sub_zero] at hh
  exact add_eq_zero_iff_eq_neg.mp hh

lemma trim_tail (h : Regular f) (ha : 0 ≤ a) (hz : Boundary f a) :
    LineDomain ray (trim f (Ioi a)) :=
  trim_domain h measurableSet_Ioi (Ioi_subset_Ioi ha) (parts h hz)

lemma trim_inside (h : Regular f) (ha : 0 ≤ a) (hab : a < b)
    (hz : Boundary f a) (hb : f b = 0) : LineDomain ray (trim f (Ioo a b)) := by
  apply trim_domain h measurableSet_Ioo (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  intro φ ht
  have h1 : Integrable (fun x => deriv f x * φ.1 x) :=
    (h.d2.continuous.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.mul_left
  have h2 : Integrable (fun x => f x * deriv φ.1 x) :=
    (h.diff.continuous.mul (φ.2.1.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      φ.2.2.deriv.mul_left
  have he := parts h hz φ ht
  rw [Rank.split_right h1 hab.le,Rank.split_right h2 hab.le,parts h (Or.inl hb) φ ht] at he
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  linarith only [he]

lemma small_tail {g : Line} (hi : Integrable g) {δ : ℝ} (hd : 0 < δ) (a : ℝ) :
    ∃ x, a < x ∧ |g x| < δ := by
  by_contra! hn
  have hh : IntegrableOn (fun _ : ℝ => δ) (Ioi a) := by
    apply hi.norm.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos hd] using hn x hx
  simp [integrableOn_const_iff,hd.ne'] at hh

end Tangential.NeumannGap

