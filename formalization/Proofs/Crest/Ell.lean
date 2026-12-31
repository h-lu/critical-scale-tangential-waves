module
public import Proofs.Crest.Center

/-! A bound on the logarithmic rate of Γf, retaining its dependence on the central slope. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Moments

lemma ell_box {p M L : ℝ} (lp : 1/4 ≤ p) (up : p ≤ 5/3) (hM : M ≤ 1+2*p)
    (h : 3*L*p ≤ (M+p)*p+1/2) :
    L ≤ 21/10 ∧ L ≤ max (5/4) (9/8+7*(p*M)/50) := by
  have hp : 0 < p := by linarith only [lp]
  have hh := mul_le_mul_of_nonneg_right hM hp.le
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h,hh,mul_nonneg (sub_nonneg.mpr lp) (sub_nonneg.mpr up),lp,up]
  rcases le_total p (2/3) with h₀|h₀
  · apply le_max_of_le_left
    apply le_of_mul_le_mul_right _ hp
    linarith only [h,hh,mul_nonneg (sub_nonneg.mpr lp) (sub_nonneg.mpr h₀)]
  apply le_max_of_le_right
  have hc : 0 ≤ p*(19/24-43*p/50+7*p^2/25)-1/6 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg (p-4/3)),sq_nonneg (792*p-1101)]
  have hd : 0 ≤ 1/3-7*p/50 := by linarith only [up]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hc,h,mul_nonneg (sub_nonneg.mpr hh) hd]

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma ell_origin : 3*rate (Gamma f) 0*rate f 0 ≤ (f 0+rate f 0)*rate f 0+1/2 := by
  have hp := h.fp 0
  have he := h.origin
  have hk := h.cen_k
  have hr := h.rec₁
  rw [h.cen_id] at hr
  have ho : f 0*f 0 = (1+rate f 0)*f 0 + k 0 := by
    have hh := congrArg (· * f 0) he
    rwa [add_mul,div_mul_cancel₀ _ hp.ne'] at hh
  have hm : rate (Gamma f) 0 * (rate f 0 * f 0) = m f 2 := by
    rw [rate_mul hp]
    exact rate_mul (h.gp _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [hk,hr,hm,congrArg (rate f 0 * ·) ho]

lemma ell {s : ℝ} (hs : 0 ≤ s) :
    rate (Gamma f) s ≤ 21/10 ∧ rate (Gamma f) s ≤ max (5/4) (9/8+7*Gamma f 0/50) := by
  have hh := ell_box h.rate_min.le h.central_rate.le
    (by linarith only [h.origin,h.ratio_le 0] : f 0 ≤ 1+2*rate f 0) h.ell_origin
  rw [rate_mul (h.fp 0)] at hh
  have he := h.g_rate self_mem_Ici hs hs
  exact ⟨he.trans hh.1,he.trans hh.2⟩

end Law
end Tangential.Crest
