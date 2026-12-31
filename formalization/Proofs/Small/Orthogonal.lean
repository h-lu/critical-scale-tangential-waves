module
public import Proofs.Small.Gap

/-! Transfer of the spectral estimate to the hyperplane orthogonal
to the trial G. Only a small residual in the first harmonic is used.
No numerical eigenvector is needed. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c tau) {t : ℝ} {x y : Space}

private lemma eliminate (hy : ‖baseP b t y‖ ≤ 14/100*‖b.R y‖)
    (ho : ⟪b.R x,b.R y⟫ = 0)
    (h : 6*‖b.R (x+y)‖^2 ≤ ⟪baseP b t (x+y),b.R (x+y)⟫) :
    58/10*‖b.R x‖^2 ≤ ⟪baseP b t x,b.R x⟫ := by
  have he : ⟪baseP b t x,b.R y⟫ = ⟪baseP b t y,b.R x⟫ :=
    (green b _ _ x y).symm.trans (real_inner_comm ..)
  have hh := (real_inner_le_norm (baseP b t y) (b.R x)).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hd := (real_inner_le_norm (baseP b t y) (b.R y)).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  rw [map_add,map_add,← real_inner_self_eq_norm_sq] at h
  simp only [inner_add_left,inner_add_right,ho,show ⟪b.R y,b.R x⟫ = 0 from
    (real_inner_comm ..).trans ho,
    he,real_inner_self_eq_norm_sq] at h
  linarith only [h,hh,hd,sq_nonneg (‖b.R x‖ - ‖b.R y‖),
    sq_nonneg ‖b.R x‖,sq_nonneg ‖b.R y‖]

lemma G_first_ne (e : Expansion c.upper) (ht : t ∈ seg) :
    ⟪b.R (G b),e.first⟫ ≠ 0 := by
  intro hz
  have hh : 6*‖b.R (G b)‖^2 ≤ ⟪baseP b t (G b),b.R (G b)⟫ :=
    e.odd_level (X_eq b) (freq_range ht).1 (Y_grade b 0) hz
  have he := hh.trans ((real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (G_base b ht) (norm_nonneg _)))
  linarith only [he,pow_le_pow_left₀ (by norm_num) (G_bound b) 2]

lemma odd_base (ht : t ∈ seg) (hx : Grade (-1) (b.B x)) (ho : ⟪b.R x,b.R (G b)⟫ = 0) :
    58/10*‖b.R x‖^2 ≤ ⟪baseP b t x,b.R x⟫ := by
  obtain ⟨e⟩ := expansion b.lines.isUpper
  let a := -⟪b.R x,e.first⟫/⟪b.R (G b),e.first⟫
  have he : ⟪b.R (x+a • G b),e.first⟫ = 0 := by
    rw [map_add,map_smul,inner_add_left,real_inner_smul_left,show
      a * ⟪b.R (G b),e.first⟫ = -⟪b.R x,e.first⟫ from div_mul_cancel₀ _ (G_first_ne b e ht),
      add_neg_cancel]
  have hg : Grade (-1) (b.B (x+a • G b)) := by
    rw [map_add,map_smul]
    exact hx.add ((Y_grade b 0).smul a)
  apply eliminate b _ _ (e.odd_level (X_eq b) (freq_range ht).1 hg he)
  · rw [map_smul,map_smul,norm_smul,norm_smul,mul_left_comm (14/100:ℝ)]
    exact mul_le_mul_of_nonneg_left (G_base b ht) (norm_nonneg _)
  rw [map_smul,real_inner_smul_right,ho,mul_zero]

lemma odd_P (ht : t ∈ seg) (hx : Grade (-1) (b.B x)) (ho : ⟪b.R x,b.R (G b)⟫ = 0) :
    55/10*‖b.R x‖^2 ≤ ⟪curP b t x,b.R x⟫ := by
  have hh := (real_inner_le_norm (baseP b t x-curP b t x) (b.R x)).trans
    (mul_le_mul_of_nonneg_right (perturb b ht x) (norm_nonneg _))
  rw [inner_sub_left] at hh
  linarith only [hh,odd_base b ht hx ho,sq_nonneg ‖b.R x‖]

end Tangential.Small
