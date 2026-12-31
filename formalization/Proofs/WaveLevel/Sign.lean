module
public import Proofs.WaveLevel.Projection

/-! The sign and zero case via the projection of the actual tangent on the isolated level. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

open WaveBorder

lemma sign_mul_pos (t : ℝ) (hs : 0 < s) : Real.sign (t*s) = Real.sign t := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [Real.sign_of_neg ht, Real.sign_of_neg (mul_neg_of_neg_of_pos ht hs)]
  · rw [zero_mul]
  rw [Real.sign_of_pos ht, Real.sign_of_pos (mul_pos ht hs)]

structure Branch (U : Wall.System g h u) (Y : graph g.Ω) (D : H g.Ω) (γ β r : ℝ) : Prop where
  gap : 0 < γ
  mass : 0 < ‖D‖
  radius : 0 < r
  law : Law U Y (β • D)
  error : ‖J g.Ω Y - r • D‖ ≤ r/4 * ‖D‖
  derivative : |β| ≤ γ*(r/4)

namespace Branch

variable (b₀ : Branch U Y D γ β r) (W : U.Resolution)
    (he : ∀ j, j ≠ i → 2*γ ≤ |W.l j|)
include b₀ he

lemma aligned : 0 < coef W i (J g.Ω Y) * coef W i D := by
  let A := coef W i (J g.Ω Y) • W.basis i
  have h₁ := off_center W b₀.law he
  rw [norm_smul,Real.norm_eq_abs] at h₁
  have h₂ : ‖J g.Ω Y - A‖ ≤ r/4*‖D‖ := by
    apply le_of_mul_le_mul_left _ b₀.gap
    rw [← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right b₀.derivative (norm_nonneg _))
  have h₃ : ‖r • D - A‖ < r*‖D‖ := by
    apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (J g.Ω Y) _)
    rw [norm_sub_rev _ (J g.Ω Y)]
    linarith only [h₂,b₀.error,mul_pos b₀.radius b₀.mass]
  have h₄ := (real_inner_le_norm (r • D - A) D).trans_lt
    (mul_lt_mul_of_pos_right h₃ b₀.mass)
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_smul_left] at h₄
  unfold coef
  unfold coef at h₄
  linarith only [h₄]

omit he in
lemma relation : W.l i * (coef W i (J g.Ω Y))^2 =
    β * (coef W i (J g.Ω Y) * coef W i D) := by
  have hv := Equation.coef b₀.law W i
  rw [real_inner_smul_right] at hv
  unfold coef
  linear_combination -⟪W.basis i,J g.Ω Y⟫ * hv

lemma sign : Real.sign (W.l i) = Real.sign β := by
  have hp := b₀.aligned W he
  have hc := sq_pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
  rw [← sign_mul_pos _ hc,b₀.relation W (i:=i),sign_mul_pos _ hp]

lemma kernel (hl : W.l i = 0) (hx : Law U X 0) :
    ∃ t : ℝ, J g.Ω X = t • J g.Ω Y := by
  have hp := b₀.aligned W he
  have hc := left_ne_zero_of_mul hp.ne'
  have hβ : β = 0 := by
    have hv := b₀.relation W (i:=i)
    rw [hl,zero_mul] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_right hp.ne'
  have hy := b₀.law
  rw [hβ,zero_smul] at hy
  refine ⟨coef W i (J g.Ω X) / coef W i (J g.Ω Y),?_⟩
  conv_lhs => rw [center_only W hx b₀.gap he]
  conv_rhs => arg 2; rw [center_only W hy b₀.gap he]
  rw [smul_smul,div_mul_cancel₀ _ hc]

end Branch

end Tangential.WaveLevel
