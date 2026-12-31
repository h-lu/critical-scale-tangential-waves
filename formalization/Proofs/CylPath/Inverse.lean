module
public import Proofs.CylPath.Metric

/-! Uniform ellipticity and the derivative of the reciprocal coefficient. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

lemma inv_y {u : Field} (hu : Differentiable ℝ u) (x : Pt) (hn : u x ≠ 0) :
    dy u⁻¹ x = -dy u x / u x ^ 2 := by
  have hv : DifferentiableAt ℝ (fun y => u (x.1,y)) x.2 :=
    (hu (x.1,x.2)).comp x.2 (f:=fun y => (x.1,y)) (by fun_prop)
  exact deriv_fun_inv'' hv hn

lemma nice (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, ∀ x, met d h ρ x ∈ Icc (1/2:ℝ) 2 := by
  filter_upwards [close d (show (0:ℝ) < 1/2 by norm_num)] with h hh ρ hρ x
  obtain ⟨hl,hr⟩ := abs_le.mp (hh ρ hρ x).1
  exact ⟨by linarith,by linarith⟩

lemma small_metric (d : Built g c A I₀) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, SmallMetric (met d h ρ) r := by
  filter_upwards [d.valid,nice d,close d (show 0 < r/4 by positivity)] with h hv hn hc ρ hρ
  have h1 (x) := (hn ρ hρ x).1
  have hp (x) : 0 < met d h ρ x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h1 x)
  have hh := hc ρ hρ
  refine ⟨hp,fun x => (hh x).1.trans (by linarith),fun x => ?_,
    fun x => (hh x).2.1.trans (by linarith),fun x => ?_⟩
  · rw [show (met d h ρ x)⁻¹ - 1 = -(met d h ρ x - 1) / met d h ρ x by
      field_simp [(hp x).ne']; ring,abs_div,abs_neg,abs_of_pos (hp x),div_le_iff₀ (hp x)]
    linarith only [hr,(hh x).1,mul_le_mul_of_nonneg_left (h1 x) hr.le]
  rw [inv_y (met_smooth d hv.1 ρ).diff x (hp x).ne',abs_div,abs_neg,abs_of_pos (sq_pos_of_pos (hp x)),
    div_le_iff₀ (sq_pos_of_pos (hp x))]
  have hs : 1/4 ≤ met d h ρ x ^ 2 := by nlinarith [h1 x]
  linarith only [(hh x).2.2,mul_le_mul_of_nonneg_left hs hr.le]

end Tangential.CylPath
