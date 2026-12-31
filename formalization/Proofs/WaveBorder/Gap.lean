module
public import Proofs.WaveQuasi.Transfer

/-! The sole exceptional coordinate and a norm estimate for the Neumann operator. -/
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


namespace Equation

lemma zero (U : Wall.System g h u) : Law U 0 0 := by
  intro Y; simp

lemma add (hx : Law U X F) (hy : Law U Y G) : Law U (X+Y) (F+G) := by
  intro Z; rw [map_add,add_apply,hx,hy,inner_add_left]

lemma smul (hx : Law U X F) (t : ℝ) : Law U (t • X) (t • F) := by
  intro Z; rw [map_smul,smul_apply,hx,real_inner_smul_left,smul_eq_mul]

lemma sub (hx : Law U X F) (hy : Law U Y G) : Law U (X-Y) (F-G) := by
  intro Z; rw [map_sub,sub_apply,hx,hy,inner_sub_left]

lemma symm (hx : Law U X F) (hy : Law U Y G) :
    ⟪F,J g.Ω Y⟫ = ⟪G,J g.Ω X⟫ := by
  rw [← hx,← hy,symmetric]

lemma coef (hx : Law U X F) (W : U.Resolution) (i : ℕ) :
    ⟪W.basis i,F⟫ = W.l i * ⟪W.basis i,J g.Ω X⟫ := by
  rw [real_inner_comm,← W.mass,← hx (W.vec i)]
  rw [symmetric,WaveQuasi.form,LevelInverse.apply,W.eigen]
  ring

lemma lower (hx : Law U X F) (W : U.Resolution)
    (hl : ∀ i, ⟪W.basis i,J g.Ω X⟫ ≠ 0 → γ ≤ |W.l i|) : γ*‖J g.Ω X‖ ≤ ‖F‖ := by
  rcases le_or_gt γ 0 with he|he
  · exact (mul_nonpos_of_nonpos_of_nonneg he (norm_nonneg _)).trans (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  refine hasSum_le ?_ ((W.basis.hasSum_inner_mul_inner (J g.Ω X) _).mul_left (γ^2))
    (W.basis.hasSum_inner_mul_inner F _)
  intro i
  rw [real_inner_comm (W.basis i) (J g.Ω X),real_inner_comm (W.basis i) F,← sq,← sq,
    coef hx W,mul_pow]
  by_cases ht : ⟪W.basis i,J g.Ω X⟫ = 0
  · simp [ht]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq.mpr ((abs_of_pos he).trans_le (hl i ht))

end Equation

structure Gap (U : Wall.System g h u) (X : graph g.Ω) (R : H g.Ω) (γ : ℝ) : Prop where
  pos : 0 < γ
  nonzero : 0 < ‖J g.Ω X‖
  equation : Law U X R
  small : 4*‖R‖ ≤ γ*‖J g.Ω X‖
  edge : ∃ (W : U.Resolution) (i : ℕ), ∀ j, j ≠ i → 2*γ ≤ |W.l j|

lemma edge_of_band (U : Wall.System g h u)
    (hb : GapForm.Band (g.eigenvalue h u) n γ ε) :
    ∃ (W : U.Resolution) (i : ℕ), ∀ j, j ≠ i → 2*γ ≤ |W.l j| := by
  obtain ⟨W⟩ := U.resolution
  refine ⟨W,2*n-1,fun j hj => ?_⟩
  by_contra! he
  rw [← W.level] at he
  have hh := hb.unique (Nat.succ_pos j) he.le
  omega

end Tangential.WaveBorder
