module
public import Proofs.Small.Principal

/-! Application of the two normal spectral comparisons. The residual
at the pure cosine identifies the low level. Throughout the segment
only the variation of the first profile enters the perturbation. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c tau) {t : ℝ}

abbrev baseP (t : ℝ) := P b (chart.freq t) (X b 0)
abbrev curP (t : ℝ) := P b (chart.freq t) (X b t)

lemma X_grade (t : ℝ) : Grade 1 (b.B (X b t)) := verifiedX.grade b t
lemma Y_grade (t : ℝ) : Grade (-1) (b.B (Y b t)) := verifiedY.grade b t

lemma X_size (ht : t ∈ seg) : ‖b.B (X b t)‖ ≤ 34/10 :=
  (verifiedX.B_le b ht).trans (by norm_num [Certificate.Chart.Data.boxSize])

lemma Y_size (ht : t ∈ seg) : ‖b.B (Y b t)‖ ≤ 181/100 := verifiedY.B_le b ht

lemma G_residual : ‖baseP b 0 (G b)‖ ≤ 1/1000 * ‖b.R (G b)‖ := by
  have hh := error_bound b true start
  rw [errorY] at hh
  exact hh.trans (by linarith only [G_bound b])

include b in
lemma first_level (e : Expansion c.upper) : e.l 1 ≤ -27/10 := by
  have he : baseP b 0 (G b) = P b 0 (X b 0) (G b) + chart.freq 0 • b.R (G b) := by
    rw [baseP,P_apply,P_apply,main_apply,main_apply,KG]
    module
  have hh := (real_inner_le_norm (baseP b 0 (G b)) (b.R (G b))).trans
    (mul_le_mul_of_nonneg_right (G_residual b) (norm_nonneg _))
  rw [he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
  have hn : 0 < ‖b.R (G b)‖^2 := pow_pos (lt_of_lt_of_le (by norm_num) (G_bound b)) _
  apply le_of_mul_le_mul_right _ hn
  linarith only [hh,hn,e.first_le (X_eq b) (G b),
    mul_le_mul_of_nonneg_right freq_at_start.1 hn.le]

lemma G_base (ht : t ∈ seg) : ‖baseP b t (G b)‖ ≤ 14/100*‖b.R (G b)‖ := by
  have he : baseP b t (G b) = baseP b 0 (G b) +
      (chart.freq t-chart.freq 0) • b.R (G b) := by
    simp only [baseP,P_apply,main_apply,KG]
    module
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (G_residual b)
    (mul_le_mul_of_nonneg_right (freq_move ht) (norm_nonneg _))).trans
      (by linarith only [norm_nonneg (b.R (G b))])

lemma perturb (ht : t ∈ seg) (x : Space) :
    ‖baseP b t x-curP b t x‖ ≤ 26/100*‖b.R x‖ := by
  have hh : baseP b t x-curP b t x = (2:ℝ) • b.prod (X b t-X b 0) x := by
    rw [baseP,curP,P_apply,P_apply,map_sub,sub_apply,smul_sub]
    abel
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := prod_bound b (X b t-X b 0) x
  rw [map_sub b.B] at he
  have hn : ‖b.B (X b t)-b.B (X b 0)‖ ≤ 13/100 := verifiedX.B_move b ht
  linarith only [he,mul_le_mul_of_nonneg_right hn (norm_nonneg (b.R x))]

lemma G_small (ht : t ∈ seg) : ‖curP b t (G b)‖ ≤ 4/10*‖b.R (G b)‖ := by
  have hh := norm_le_norm_sub_add (curP b t (G b)) (baseP b t (G b))
  rw [norm_sub_rev] at hh
  linarith only [hh,G_base b ht,perturb b ht (G b)]

lemma even_P (ht : t ∈ seg) {x : Space} (hx : Grade 1 (b.B x)) :
    24/10*‖b.R x‖ ≤ ‖curP b t x‖ := by
  obtain ⟨e⟩ := expansion b.lines.isUpper
  have hh : 27/10*‖b.R x‖ ≤ ‖baseP b t x‖ :=
    e.even_gap (X_eq b) (freq_range ht).1 (first_level b e) hx
  linarith only [hh,norm_le_norm_sub_add (baseP b t x) (curP b t x),
    perturb b ht x,norm_nonneg (b.R x)]

end Tangential.Small
