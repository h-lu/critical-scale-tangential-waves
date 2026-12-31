module
public import Proofs.ModeMoment.Velocity

/-! An interior derivative bound for an equation in divergence form on the fast tangential scale. -/
@[expose] public noncomputable section
namespace Tangential.ModeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall TubeSource TubeWeak ReflectLift
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C D B M k r δ η : ℝ} {f V u R : Field} {w : Deformation.Double}
  {A : ℝ → Field} {cell : Cells}

variable {r₁ r₂ : Field} {y t : ℝ}

variable {X Y Z : Line}

def flux (h : ℝ) (X Y : Line) : Line := fun t => h * deriv X t + Y t

lemma flux_change (hh : 0 < h) (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (he : ∀ t, h^2 * deriv (deriv X) t + h * deriv Y t = Z t)
    (hz : ∀ t ∈ Icc y (y+h), |Z t| ≤ M) (ht : t ∈ Icc y (y+h)) :
    |flux h X Y t - flux h X Y y| ≤ M := by
  have h₁ := (contDiff_infty_iff_deriv.mp hx).2.differentiable (by simp)
  have h₂ := hy.differentiable (by simp)
  have hd (z : ℝ) : HasDerivAt (flux h X Y) (Z z / h) z := by
    rw [← he z,show (h^2 * deriv (deriv X) z + h * deriv Y z) / h =
      h * deriv (deriv X) z + deriv Y z by field_simp]
    exact ((h₁ z).hasDerivAt.const_mul h).add (h₂ z).hasDerivAt
  have hm (z : ℝ) (h₀ : z ∈ Icc y (y+h)) : ‖deriv (flux h X Y) z‖ ≤ M / h := by
    rw [(hd z).deriv,Real.norm_eq_abs,abs_div,abs_of_pos hh]
    exact div_le_div_of_nonneg_right (hz z h₀) hh.le
  have h₀ : y ∈ Icc y (y+h) := ⟨le_rfl,le_add_of_nonneg_right hh.le⟩
  have hM := (abs_nonneg _).trans (hz y h₀)
  have hl := (convex_Icc y (y+h)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) hm h₀ ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left (show t-y ≤ h by linarith only [ht.2])
    (div_nonneg hM hh.le)).trans_eq (div_mul_cancel₀ M hh.ne'))

lemma slope (hh : 0 < h) (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (he : ∀ t, h^2 * deriv (deriv X) t + h * deriv Y t = Z t)
    (hb : ∀ t ∈ Icc y (y+h), |X t| ≤ M ∧ |Y t| ≤ M ∧ |Z t| ≤ M) :
    |h * deriv X y| ≤ 5*M := by
  have ht : y < y+h := lt_add_of_pos_right y hh
  obtain ⟨t,hm,hd⟩ := exists_deriv_eq_slope X ht hx.continuous.continuousOn
    (hx.differentiable (by simp)).differentiableOn
  have hc := Ioo_subset_Icc_self hm
  have ha := flux_change hh hx hy he (fun z hz => (hb z hz).2.2) hc
  have hs := hb y (left_mem_Icc.mpr ht.le)
  have hf := hb (y+h) (right_mem_Icc.mpr ht.le)
  have hk : h * deriv X t = X (y+h)-X y := by
    rw [hd,add_sub_cancel_left,mul_div_cancel₀ _ hh.ne']
  rw [flux,flux,hk] at ha
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hs.1,abs_le.mp hs.2.1,
    abs_le.mp hf.1,abs_le.mp (hb t hc).2.1]

end Tangential.ModeMoment
