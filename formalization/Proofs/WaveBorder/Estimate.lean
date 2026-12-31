module
public import Proofs.WaveBorder.Orthogonal

/-! Uniform estimates allowing inhomogeneous phase constraints. -/
@[expose] public noncomputable section
namespace Tangential.WaveBorder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {U : Wall.System g h u} {X Y Z₁ : graph g.Ω}
  {R F G E : H g.Ω} {γ ε l α β C D K B : ℝ} {i j : ℕ}


structure Size (U : Wall.System g h u) (X : graph g.Ω) (R : H g.Ω) (γ K : ℝ) : Prop
    extends Gap U X R γ where
  one : 1 ≤ K
  upper : γ ≤ 1
  gap : 1 ≤ K*γ
  mass : 1 ≤ K*‖J g.Ω X‖
  diffusion : 1 ≤ K*h^2
  potential : ∀ Y : graph g.Ω, ‖Wall.mult U.w (J g.Ω Y)‖ ≤ K*‖J g.Ω Y‖

namespace Size
variable (q : Size U X R γ K)
include q

lemma positive : 0 < K := one_pos.trans_le q.one

lemma estimates (hy : Law U Y (F+β • J g.Ω X))
    (hf : ‖F‖ ≤ D) (hm : |⟪J g.Ω Y,J g.Ω X⟫| ≤ D) :
    ‖J g.Ω Y‖ ≤ 6*K^2*D ∧ |β| * ‖J g.Ω X‖ ≤ 3*K*D ∧ |β| ≤ 3*K^2*D := by
  let t := ⟪J g.Ω Y,J g.Ω X⟫ / ‖J g.Ω X‖^2
  have hk := q.positive
  have hp := q.nonzero
  have hd := (norm_nonneg _).trans hf
  have hl : D ≤ K*D := le_mul_of_one_le_left hd q.one
  have htt : t*‖J g.Ω X‖^2 = ⟪J g.Ω Y,J g.Ω X⟫ :=
    div_mul_cancel₀ _ (sq_pos_of_pos hp).ne'
  have ht : |t| * ‖J g.Ω X‖ ≤ K*D := by
    rw [← htt,abs_mul,abs_of_nonneg (sq_nonneg ‖J g.Ω X‖)] at hm
    linarith only [mul_le_mul_of_nonneg_left q.mass (mul_nonneg (abs_nonneg t) hp.le),
      mul_le_mul_of_nonneg_left hm hk.le]
  have hh : ⟪J g.Ω (Y-t • X),J g.Ω X⟫ = 0 := by
    rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,htt,sub_self]
  have he := Equation.sub hy (Equation.smul q.equation t)
  rw [add_sub_right_comm] at he
  obtain ⟨hc,hb⟩ := q.constrained he hh
  have hq := mul_le_mul_of_nonneg_left
    (q.small.trans (mul_le_of_le_one_left hp.le q.upper)) (abs_nonneg t)
  have ha := norm_sub_le F (t • R)
  rw [norm_smul,Real.norm_eq_abs] at ha
  have hw := norm_sub_norm_le (J g.Ω Y) (J g.Ω (t • X))
  rw [← map_sub,map_smul,norm_smul,Real.norm_eq_abs] at hw
  have hu : γ*‖J g.Ω Y‖ ≤ 6*K*D := by
    linarith only [mul_le_mul_of_nonneg_left hw q.pos.le,
      mul_le_mul_of_nonneg_left q.upper (mul_nonneg (abs_nonneg t) hp.le),hc,hq,ha,hl,ht,hf]
  have hb' : |β| * ‖J g.Ω X‖ ≤ 3*K*D := by
    linarith only [hb,hq,ha,ht,hl,hf,hd]
  refine ⟨?_,hb',?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hu hk.le,
      mul_le_mul_of_nonneg_right q.gap (norm_nonneg (J g.Ω Y))]
  linarith only [mul_le_mul_of_nonneg_left hb' hk.le,
    mul_le_mul_of_nonneg_left q.mass (abs_nonneg β)]

end Size

end Tangential.WaveBorder
