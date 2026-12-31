module
public import Proofs.Crest.Rayleigh

/-! Two explicit affine estimates on the curvature rate with rational certificates for the tangents. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

lemma tangent {p w A B z : ℝ} (hp : 0 < p) (hw : 0 < w) (hz : 0 < z) (hb : 0 < B)
    (h₁ : 2*B*w*z^3 ≤ 2) (h₂ : 2+B*w-A ≤ 3*B*w*z^2) :
    2*(1-1/√(1+p/w)) ≤ A+B*p := by
  let y := √(1+p/w)
  have hy : 0 < y := by unfold y; positivity
  have he : p = w*(y^2-1) := by
    unfold y
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  change 2*(1-1/y) ≤ A+B*p
  rw [he]
  have hx := mul_nonneg (mul_nonneg (mul_pos hb hw).le (sq_nonneg (y-z)))
    (by positivity : 0 ≤ y+2*z)
  have hh := mul_le_mul_of_nonneg_right h₂ hy.le
  field_simp
  linarith only [h₁,hx,hh]

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma b₁ : rate k 0 ≤ 5/8 + Gamma f 0/2 := by
  have hu := h.rayleigh (show (0:ℝ) < 2 by norm_num)
  have ht := tangent (h.fp_rate 0) (w:=2) (z:=1) (A:=0) (B:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show beta 2 = 5/8 by norm_num [beta]] at hu
  rw [← rate_mul (h.fp 0)]
  linarith only [hu,mul_le_mul_of_nonneg_left ht (h.fp 0).le]

lemma b₂ : rate k 0 ≤ (153+13*Gamma f 0)/100 := by
  have hu := h.rayleigh (show (0:ℝ) < 5 by norm_num)
  have ht := tangent (h.fp_rate 0) (w:=5) (z:=11541/10000) (A:=69/1300) (B:=13/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show beta 5 = 13/10 by norm_num [beta]] at hu
  rw [← rate_mul (h.fp 0)]
  linarith only [hu,mul_le_mul_of_nonneg_left ht (h.fp 0).le,h.central_height]

theorem b_upper (s : ℝ) :
    rate k s ≤ min ((153+13*Gamma f 0)/100) (5/8 + Gamma f 0/2) :=
  (h.b_bound s).trans (le_min h.b₂ h.b₁)

end Law
end Tangential.Crest
