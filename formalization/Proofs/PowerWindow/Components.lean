module
public import Proofs.PowerWindow.Density

/-! Simultaneous control of the value and scaled first derivatives in the full normal interval. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}


def envelope (f : Field) (p : Pt) := |f p| + |dx f p| + |dy f p|

lemma components (P : Wall.Layer.Patch g) (hh : 0 < h) (hρ : 0 < ρ) (ht : 0 < t)
    (hw : Confining g h u k t) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hp : slot ρ h y p ∈ cover g h) (Z : ℝ) :
    envelope (wave P ρ h y Z f) p ≤ (1+6/ρ)*√(density g ρ h y Z u k f p) := by
  let F := ModeChart.localized P Z f
  let q := slot ρ h y p
  let x := chart g h q
  let B := √(density g ρ h y Z u k f p)
  have hd : 0 ≤ density g ρ h y Z u k f p :=
    le_trans (by positivity) (weighted P hh hw hp Z f)
  have ha := lower P hh hw hp Z f
  have hu : |wave P ρ h y Z f p| ≤ B := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (mul_nonneg ht.le (abs_nonneg _)))).trans (weighted P hh hw hp Z f))
  have h₀ : (h*dx F x)^2 + (h*dy F x)^2 ≤ density g ρ h y Z u k f p :=
    (le_add_of_nonneg_right (by positivity)).trans ha
  have hl : |h*dx F x| ≤ B := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans h₀)
  have hr : |h*dy F x| ≤ B := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans h₀)
  have hs : ContDiff ℝ ∞ F := smooth_loc P Z hf
  have he {v : Pt} (hv : mag v = 1) :=
    ModeChart.gradient_le (hs.differentiable (by simp)) hl hr hv
  have hs' : ContDiff ℝ ∞ (g.tubeField h F) := hs.comp (chart_smooth P.geo h)
  have hx : |dx (wave P ρ h y Z f) p| ≤ ρ⁻¹ * (2*B) := by
    change |dx (pull ρ h y (g.tubeField h F)) p| ≤ _
    rw [first_x hs',Pi.smul_apply,smul_eq_mul,read,TubeLap.first_y P.geo hs,
      abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    exact mul_le_mul_of_nonneg_left (he (P.geo.frame.n_unit _)) (inv_pos.mpr hρ).le
  have hy : |dy (wave P ρ h y Z f) p| ≤ ρ⁻¹ * (2*(2*B)) := by
    change |dy (pull ρ h y (g.tubeField h F)) p| ≤ _
    rw [first_y hs',Pi.smul_apply,smul_eq_mul,read,TubeLap.first_x P.geo hs,
      div_eq_inv_mul,mul_assoc,mul_left_comm h,abs_mul,abs_of_pos (inv_pos.mpr hρ),
      abs_mul (factor ..)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (factor_abs P.geo hp)
      (he (P.geo.unit _)) (abs_nonneg _) zero_le_two) (inv_pos.mpr hρ).le
  exact (add_le_add (add_le_add hu hx) hy).trans_eq (by unfold B; ring)

lemma envelope_cont (hf : ContDiff ℝ ∞ f) : Continuous (envelope f) :=
  (hf.continuous.abs.add (dx_smooth hf).continuous.abs).add (dy_smooth hf).continuous.abs

end Tangential.PowerWindow
