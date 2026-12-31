module
public import Proofs.Crest.Tests
public import Proofs.Graph.Estimate

/-! Global potential shape and the explicit lower values at the start of the tail. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {c : Cells} (hc : c.Lines)
include hc

lemma Vpos (s : ℝ) : 0 < c.V s := zero_lt_one.trans_le (hc.V_min s)

lemma Vconvex (s : ℝ) : 0 < deriv (deriv c.V) s := by
  rw [Cells.V_scale,deriv_scaleLine,deriv_scaleLine,scaleLine]
  have := hc.unitScale_pos
  have := hc.v₀_pos
  exact mul_pos (by positivity) (hc.isUpper.curvature _)

lemma V_slope {s : ℝ} (hs : 0 ≤ s) : s * deriv c.V s ≤ c.V s := by
  rw [Cells.V_scale,deriv_scaleLine,scaleLine,scaleLine]
  have hx := mul_nonneg hc.unitScale_pos.le hs
  have hl := (mul_le_of_le_one_right hx (abs_le.mp (hc.isUpper.slope_one (c.unitScale*s))).2).trans
    ((le_abs_self _).trans (hc.isUpper.above _).le)
  have hv := hc.v₀_pos
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*c.v₀⁻¹)]

lemma V_increase : MonotoneOn c.V (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.V_even.smooth.continuous.continuousOn
    hc.V_even.diff.differentiableOn
  rw [interior_Ici]
  intro t ht
  rw [(slope hc t).deriv]
  exact mul_nonneg (mem_Ioi.mp ht).le (hc.slopeV_pos _).le

lemma V_deriv_increase : Monotone (deriv c.V) :=
  (strictMono_of_deriv_pos (fun s => Vconvex hc s)).monotone

lemma start_tail {s : ℝ} (hs : 0 ≤ s) (hx : 3 ≤ s^2) :
    131/80 ≤ c.V s ∧ 21/20 ≤ s^2*c.slopeV s := by
  have he : (√3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have ht : √3 ≤ s := Real.sqrt_le_iff.mpr ⟨hs,hx⟩
  have hv := hc.V_lower (√3)
  have hu := hc.slopeV_lower (√3)
  rw [show (√3)^4 = (3:ℝ)^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,he]] at hv
  rw [he] at hu hv
  refine ⟨(show 131/80 ≤ c.V (√3) by linarith only [hv]).trans
    (V_increase hc (Real.sqrt_nonneg _) hs ht),?_⟩
  have hd := V_deriv_increase hc ht
  rw [(slope hc _).deriv,(slope hc _).deriv] at hd
  have hh := mul_le_mul ht hd (mul_nonneg (Real.sqrt_nonneg _) (hc.slopeV_pos _).le) hs
  rw [← mul_assoc,← sq,he,← mul_assoc,← sq] at hh
  linarith only [hu,hh]

end Tangential.Crest
