module
public import Proofs.Crest.Moments

/-! Normalization of the central moments and the strict universal bounds. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Moments
namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma cen_id : m f 1 = rate f 0*f 0 := (rate_mul (h.fp 0)).symm

lemma cen_k : rate f 0*k 0 ≤ m k 1 :=
  (mul_le_mul_of_nonneg_right (h.k_ge (le_refl 0)) (h.kp 0).le).trans_eq (rate_mul (h.kp 0))

lemma cen_r : f 0*(rate f 0)^2 ≤ m f 2 := by
  have h₀ : m f 1^2 ≤ f 0*m f 2 := h.fcm.log_convex h.fc (h.fp 0)
  rw [h.cen_id] at h₀
  apply le_of_mul_le_mul_left _ (h.fp 0)
  linarith only [h₀]

set_option maxHeartbeats 800000 in
lemma normalized_tests {p : ℝ} (he : p = rate f 0) :
    Central.Tests (1/p) (k 0/(f 0*p)) (m k 1/(f 0*p^2)) (m k 2/(f 0*p^3)) (m k 3/(f 0*p^4))
      (m f 2/(f 0*p^2)) (m f 3/(f 0*p^3)) (m f 4/(f 0*p^4))
      (f 0/p) (2*(f 0/p)-1/p) (-m c.V 2/p^3) (-m c.V 3/p^4) := by
  have hp := he.symm ▸ h.fp_rate 0
  have hf := h.fp 0
  have hk := h.kp 0
  have h₀ : f 0 = 1 + p + k 0/f 0 := he.symm ▸ h.origin
  have h₁ : m f 1 = p*f 0 := he.symm ▸ h.cen_id
  have h₂ : p*k 0 ≤ m k 1 := he.symm ▸ h.cen_k
  have h₃ : f 0*p^2 ≤ m f 2 := he.symm ▸ h.cen_r
  have h₄ : k 0 ≤ p*f 0 := (h.gap 0).trans_eq h₁
  have hd : 0 < -m c.V 2 := lt_trans (by norm_num) h.lines.central_bounds.1
  have hd' : -m c.V 3 ≤ 1/20 := by linarith only [h.lines.V_m₃,hd]
  refine ⟨by positivity,by positivity,?_,?_,?_,?_,rfl,by positivity,?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    linarith only [h₄]
  · field_simp
    linarith only [h₂]
  · exact (one_le_div (by positivity)).mpr h₃
  · field_simp at h₀ ⊢
    linarith only [h₀]
  · rw [div_pow,one_pow,div_right_comm]
    exact div_le_div_of_nonneg_right hd' (by positivity)
  · have a := h.rec₁
    rw [h₁] at a
    field_simp
    linarith only [a]
  · have a := h.rec₂
    rw [h₁] at a
    field_simp
    linarith only [a]
  · have a := h.rec₃
    rw [h₁] at a
    field_simp
    linarith only [a]
  · field_simp
    linarith only [h.k_test p]
  · have a := h.g_test p
    rw [h₁] at a
    field_simp
    linarith only [a]
  · have a := h.f_test p
    rw [h₁] at a
    field_simp
    linarith only [a]

theorem central_rate : rate f 0 < 5/3 := by
  have hh := Central.reciprocal (h.normalized_tests rfl)
  rw [lt_div_iff₀ (h.fp_rate 0)] at hh
  linarith only [hh]

theorem central_height : f 0 < 13/3 := by
  linarith only [h.central_rate,h.origin,h.ratio_le 0]

theorem central_slope : Gamma f 0 < 65/9 := by
  rw [← rate_mul (h.fp 0)]
  exact (mul_lt_mul_of_pos_right h.central_rate (h.fp 0)).trans
    (by linarith only [h.central_height])

end Law
end Tangential.Crest
