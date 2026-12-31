module
public import Proofs.Interface.Geometry

/-! Homogeneity of the normal and tangential scales, and the
common lower bound along the entire slope deformation. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
variable {κ κ' ρ : ℝ} {g : Geometry} {c : Cells}

lemma third_pos (h : 0 < κ) : 0 < third κ := rpow_pos_of_pos h _
lemma twoThirds_pos (h : 0 < κ) : 0 < twoThirds κ := rpow_pos_of_pos h _
lemma fourThirds_pos (h : 0 < κ) : 0 < fourThirds κ := rpow_pos_of_pos h _

lemma third_cube (h : 0 < κ) : third κ ^ 3 = κ := by
  unfold third
  rw [← rpow_mul_natCast h.le]
  norm_num

lemma third_sq (h : 0 < κ) : third κ ^ 2 = twoThirds κ := by
  unfold third twoThirds
  rw [← rpow_mul_natCast h.le]
  norm_num

lemma twoThirds_sq (h : 0 < κ) : twoThirds κ ^ 2 = fourThirds κ := by
  unfold twoThirds fourThirds
  rw [← rpow_mul_natCast h.le]
  norm_num

lemma fourThirds_eq (h : 0 < κ) : fourThirds κ = third κ * κ := by
  rw [← twoThirds_sq h,← third_sq h]
  nth_rw 3 [← third_cube h]
  ring

lemma third_mono (h : 0 < κ) (he : κ ≤ κ') : third κ ≤ third κ' :=
  rpow_le_rpow h.le he (by norm_num)

lemma fourThirds_mono (h : 0 < κ) (he : κ ≤ κ') : fourThirds κ ≤ fourThirds κ' :=
  rpow_le_rpow h.le he (by norm_num)

lemma fourThirds_strict (h : 0 < κ) (he : κ < κ') : fourThirds κ < fourThirds κ' :=
  rpow_lt_rpow h.le he (by norm_num)

namespace Geometry.Admissible
variable (h : g.Admissible)
include h

lemma smooth_pow (d : ℝ) : ContDiff ℝ ∞ (fun y => g.κ y ^ d) :=
  h.kappa.rpow_const_of_ne (fun y => (h.pos y).ne')

lemma third_cont : Continuous (fun y => third (g.κ y)) := (h.smooth_pow _).continuous
lemma fourThirds_cont : Continuous (fun y => fourThirds (g.κ y)) := (h.smooth_pow _).continuous

lemma slope_min {t : ℝ} (ht : ∀ y, g.κ t ≤ g.κ y)
    (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) : g.κ t ≤ g.slopePath ρ y := by
  have hb := intervalIntegral.integral_mono_on (μ:=volume) h.length.le
    (intervalIntegrable_const (c:=third (g.κ t))) (h.third_cont.intervalIntegrable _ _)
    (fun x _ => third_mono (h.pos t) (ht x))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
  have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr.2)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (third_mono (h.pos t) (ht y)) hr.1) h.length.le
  unfold slopePath
  conv_lhs => rw [← third_cube (h.pos t)]
  refine pow_le_pow_left₀ (third_pos (h.pos t)).le ?_ _
  rw [← sub_le_iff_le_add,le_div_iff₀ h.length]
  linarith only [h₁,h₂]

lemma slope_pos (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) : 0 < g.slopePath ρ y := by
  obtain ⟨t,ht⟩ := h.k_min
  exact (h.pos t).trans_le (h.slope_min ht hr y)

lemma path_one (y : ℝ) : g.slopePath 1 y = g.κ y := by
  simp [slopePath,third_cube (h.pos y)]

lemma J_smooth (c : Cells) : ContDiff ℝ ∞ (g.J c) := contDiff_const.mul (h.smooth_pow _)
lemma J_period (c : Cells) : Function.Periodic (g.J c) g.ell :=
  h.k_period.comp (fun x => c.jMax*fourThirds x)

end Geometry.Admissible
end Tangential
