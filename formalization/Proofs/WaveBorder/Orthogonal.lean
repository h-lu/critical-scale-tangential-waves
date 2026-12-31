module
public import Proofs.WaveBorder.Gap

/-! Eliminating the exceptional spectral coordinate by the prescribed phase vector. -/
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


namespace Gap
variable (q : Gap U X R γ)
include q

lemma inner_ne {W : U.Resolution} (he : ∀ j, j ≠ i → 2*γ ≤ |W.l j|) :
    ⟪W.basis i,J g.Ω X⟫ ≠ 0 := by
  intro hz
  have hl := Equation.lower (γ:=2*γ) q.equation W
    (fun j hj => he j (fun hh => hj (hh.symm ▸ hz)))
  linarith only [q.small,hl,mul_pos q.pos q.nonzero]

lemma orthogonal (hy : Law U Y F) (ho : ⟪J g.Ω Y,J g.Ω X⟫ = 0) :
    γ*‖J g.Ω Y‖ ≤ ‖F‖ := by
  obtain ⟨W,i,he⟩ := q.edge
  let t := -⟪W.basis i,J g.Ω Y⟫ / ⟪W.basis i,J g.Ω X⟫
  have h₁ : ⟪W.basis i,J g.Ω (Y+t • X)⟫ = 0 := by
    rw [map_add,map_smul,inner_add_right,real_inner_smul_right,
      show t * _ = _ from div_mul_cancel₀ _ (q.inner_ne he),add_neg_cancel]
  have hl := Equation.lower (γ:=2*γ) (Equation.add hy (Equation.smul q.equation t)) W
    (fun j hj => he j (fun hh => hj (hh.symm ▸ h₁)))
  have hh := hl.trans (norm_add_le ..)
  rw [norm_smul,Real.norm_eq_abs] at hh
  have hn : ‖J g.Ω (Y+t • X)‖^2 = ‖J g.Ω Y‖^2 + (|t| *‖J g.Ω X‖)^2 := by
    rw [map_add,map_smul,GapForm.mass_expansion,ho,mul_zero,add_zero,mul_pow,sq_abs]
  have hy' : ‖J g.Ω Y‖ ≤ ‖J g.Ω (Y+t • X)‖ :=
    le_of_sq_le_sq (hn.symm ▸ le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have hx' : |t| *‖J g.Ω X‖ ≤ ‖J g.Ω (Y+t • X)‖ :=
    le_of_sq_le_sq (hn.symm ▸ le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  linarith only [hh,mul_le_mul_of_nonneg_left q.small (abs_nonneg t),
    mul_le_mul_of_nonneg_left hy' q.pos.le,mul_le_mul_of_nonneg_left hx' q.pos.le,
    mul_nonneg (abs_nonneg t) (norm_nonneg R)]

lemma scalar (hy : Law U Y (F+β • J g.Ω X)) :
    |β| *‖J g.Ω X‖ ≤ ‖F‖ + γ/4*‖J g.Ω Y‖ := by
  have he := Equation.symm hy q.equation
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  have hq : |β| *‖J g.Ω X‖^2 ≤ ‖R‖*‖J g.Ω Y‖ + ‖F‖*‖J g.Ω X‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖J g.Ω X‖),← abs_mul,
      show β*‖J g.Ω X‖^2 = _ from eq_sub_of_add_eq' he]
    exact (abs_sub ..).trans (add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..))
  apply le_of_mul_le_mul_right _ q.nonzero
  linarith only [hq,mul_le_mul_of_nonneg_right q.small (norm_nonneg (J g.Ω Y))]

lemma constrained (hy : Law U Y (F+β • J g.Ω X)) (ho : ⟪J g.Ω Y,J g.Ω X⟫ = 0) :
    γ*‖J g.Ω Y‖ ≤ 4*‖F‖ ∧ |β| *‖J g.Ω X‖ ≤ 2*‖F‖ := by
  have hl := (q.orthogonal hy ho).trans (norm_add_le ..)
  rw [norm_smul,Real.norm_eq_abs] at hl
  constructor <;> linarith only [hl,q.scalar hy,norm_nonneg F]

end Gap

end Tangential.WaveBorder
