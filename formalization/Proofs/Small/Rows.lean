module
public import Proofs.Small.System

/-! Row bounds for the bordered derivative. Keeping the full mass
normalization exposes the factor 3.5 in the scalar equation. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
open scoped RealInnerProductSpace
variable {c : Cells} {b : Frame c tau} {t : ℝ} {x : Triple}

lemma X_prod (b : Frame c tau) (ht : t ∈ seg) (v : Space) :
    ‖b.prod (X b t) v‖ ≤ 34/10*‖b.R v‖ :=
  (prod_bound b _ _).trans (mul_le_mul_of_nonneg_right (X_size b ht) (norm_nonneg _))

lemma Y_prod (b : Frame c tau) (ht : t ∈ seg) (v : Space) :
    ‖b.prod (Y b t) v‖ ≤ 181/100*‖b.R v‖ :=
  (prod_bound b _ _).trans (mul_le_mul_of_nonneg_right (Y_size b ht) (norm_nonneg _))

lemma angX (b : Frame c tau) (ht : t ∈ seg) : ‖b.angularOp (X b t)‖ ≤ 28/100 :=
  (verifiedX.K_le b ht).trans (by norm_num)
lemma angY (b : Frame c tau) (ht : t ∈ seg) : ‖b.angularOp (Y b t)‖ ≤ 37/10 :=
  (verifiedY.K_le b ht).trans (by norm_num)
lemma angY_diff (b : Frame c tau) (ht : t ∈ seg) :
    ‖b.angularOp (Y b t)-b.R (G b)‖ ≤ 5/100 := by
  rw [← KG]
  exact (verifiedY.K_move b ht).trans (by norm_num)

lemma row₁ (b : Frame c tau) (ht : t ∈ seg) (x : Triple) :
    ‖curP b t x.1‖ ≤ ‖lin₁ b t x‖ + 73/100 * ‖b.R x.2.1‖ + 28/100 * |x.2.2| := by
  have he : curP b t x.1 = lin₁ b t x + (2*t) • b.prod (Y b t) x.2.1 -
      x.2.2 • b.angularOp (X b t) := by unfold lin₁; abel
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (by norm_num) ht.1)]
  have h₁ := mul_le_mul (show 2*t ≤ 2/5 by linarith only [ht.2]) (Y_prod b ht x.2.1)
    (norm_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (angX b ht) (abs_nonneg x.2.2)
  linarith only [h₁,h₂,norm_nonneg (b.R x.2.1)]

lemma row₂ (b : Frame c tau) (ht : t ∈ seg) (x : Triple) :
    ‖curP b t x.2.1 + x.2.2 • b.R (G b)‖ ≤
      ‖lin₂ b t x‖ + 362/100*‖b.R x.1‖ + 5/100*|x.2.2| := by
  have he : curP b t x.2.1 + x.2.2 • b.R (G b) = lin₂ b t x +
      (2:ℝ) • b.prod (Y b t) x.1 - x.2.2 • (b.angularOp (Y b t) - b.R (G b)) := by
    rw [lin₂,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [Y_prod b ht x.1,mul_le_mul_of_nonneg_left (angY_diff b ht) (abs_nonneg x.2.2)]

lemma second_test (ht : t ∈ seg) (hx : x ∈ good b) (ho : (linear b t x).2.2 = 0) :
    55/10*‖b.R x.2.1‖ ≤ ‖lin₂ b t x‖ + 362/100*‖b.R x.1‖ + 5/100*|x.2.2| := by
  let v := x.2.1
  have hh := odd_P b ht (x:=v) (mem_good.mp hx).2 ho
  have he := real_inner_le_norm (curP b t v + x.2.2 • b.R (G b)) (b.R v)
  have hz : ⟪b.R (G b),b.R v⟫ = 0 := (real_inner_comm ..).trans ho
  rw [inner_add_left,real_inner_smul_left,hz,mul_zero,add_zero] at he
  refine le_trans ?_ (row₂ b ht x)
  by_cases h : ‖b.R v‖ = 0
  · change 55/10*‖b.R v‖ ≤ _
    rw [h,mul_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right (by rw [mul_assoc,← sq]; exact hh.trans he)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

lemma scalar_test (b : Frame c tau) (ht : t ∈ seg) (x : Triple) :
    345/100*|x.2.2| ≤ ‖lin₂ b t x‖ + 362/100*‖b.R x.1‖ + 4/10*‖b.R x.2.1‖ := by
  let v := x.2.1
  let g := b.R (G b)
  let f := curP b t v + x.2.2 • g
  have he : x.2.2 * ‖g‖^2 = ⟪f,g⟫ - ⟪b.R v,curP b t (G b)⟫ := by
    unfold f g
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      curP,green]
    ring
  have hh : |x.2.2| * ‖g‖^2 ≤ ‖f‖*‖g‖ + ‖b.R v‖*(4/10*‖g‖) := by
    rw [← abs_of_nonneg (sq_nonneg ‖g‖),← abs_mul,he]
    exact (abs_sub ..).trans (add_le_add (abs_real_inner_le_norm ..)
      ((abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left (G_small b ht) (norm_nonneg _))))
  have hm : 35/10 ≤ ‖g‖ := G_bound b
  have hk : |x.2.2| * ‖g‖ ≤ ‖f‖ + 4/10 * ‖b.R v‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖g‖ by linarith only [hm])
    linarith only [hh]
  have hn : ‖f‖ ≤ ‖lin₂ b t x‖ + 362/100*‖b.R x.1‖ + 5/100*|x.2.2| := row₂ b ht x
  linarith only [hk,hn,mul_le_mul_of_nonneg_left hm (abs_nonneg x.2.2)]

end Tangential.Small
