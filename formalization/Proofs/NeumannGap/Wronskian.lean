module
public import Proofs.NeumannGap.Cross

/-! The Wronskian reaches a negative stationary value before the ratio can turn. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {f k : Line} {r t : ℝ}

lemma Regular.wr_int (h : Regular f) (hk : Regular k) : Integrable (wr f k) :=
  (h.size.der.integrable_mul hk.size.mass).sub (h.size.mass.integrable_mul hk.size.der)

lemma Regular.wr_cont (h : Regular f) (hk : Regular k) : Continuous (wr f k) :=
  (h.d2.continuous.mul hk.diff.continuous).sub (h.diff.continuous.mul hk.d2.continuous)

lemma Regular.wr_eq (h : Regular f) (hk : Regular k) (s : ℝ) :
    deriv (wr f k) s = deriv (deriv f) s * k s - f s * deriv (deriv k) s :=
  (wr_deriv (h.diff _) (hk.diff _) (h.d2 _).hasDerivAt (hk.d2 _).hasDerivAt).deriv

lemma Regular.wr_d (h : Regular f) (hk : Regular k) : Continuous (deriv (wr f k)) := by
  rw [funext (h.wr_eq hk)]
  exact (h.second_cont.mul hk.diff.continuous).sub (h.diff.continuous.mul hk.second_cont)

lemma Regular.ratio_eq (h : Regular f) (hk : Regular k) (hp : ∀ x, 0 < k x) (s : ℝ) :
    deriv (f / k) s = wr f k s / k s^2 :=
  ((h.diff s).hasDerivAt.div (hk.diff s).hasDerivAt (hp s).ne').deriv

lemma minimum (h : Regular f) (hk : Regular k) (hp : ∀ x, 0 < k x)
    (hz : f r = 0) (hd : deriv f r ≤ 0) (hn : deriv (deriv f) r < 0) :
    ∃ t, r < t ∧ deriv (wr f k) t = 0 ∧ wr f k t < 0 ∧ f t < 0 := by
  have h₁ : wr f k r ≤ 0 := by
    rw [wr,hz,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hd (hp r).le
  have h₂ : deriv (wr f k) r < 0 := by
    rw [h.wr_eq hk,hz,zero_mul,sub_zero]
    exact mul_neg_of_neg_of_pos hn (hp r)
  obtain ⟨b,hb,he,hg⟩ := critical (h.wr_int hk) (h.wr_cont hk) (h.wr_d hk) h₁ h₂
  have hc : Continuous (f / k) := h.diff.continuous.div hk.diff.continuous fun s => (hp s).ne'
  have ha := strictAntiOn_of_deriv_neg (convex_Icc r b) hc.continuousOn (by
    rw [interior_Icc]
    intro s hs
    rw [h.ratio_eq hk hp]
    exact div_neg_of_neg_of_pos (hg s ⟨hs.1,hs.2.le⟩) (sq_pos_of_pos (hp s)))
  have hr := ha (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  rw [Pi.div_apply,Pi.div_apply,hz,zero_div,div_lt_iff₀ (hp b),zero_mul] at hr
  exact ⟨b,hb,he,hg b ⟨hb,le_rfl⟩,hr⟩

lemma subtract_slope (h : Regular f) (hk : Regular k) (c s : ℝ) :
    deriv (fun x => f x - c*k x) s = deriv f s - c * deriv k s :=
  ((h.diff s).hasDerivAt.sub ((hk.diff s).hasDerivAt.const_mul c)).deriv

lemma subtract_second (h : Regular f) (hk : Regular k) (c s : ℝ) :
    deriv (deriv (fun x => f x - c*k x)) s = deriv (deriv f) s - c * deriv (deriv k) s := by
  rw [funext (subtract_slope h hk c)]
  exact ((h.d2 s).hasDerivAt.sub ((hk.d2 s).hasDerivAt.const_mul c)).deriv

end Tangential.NeumannGap

