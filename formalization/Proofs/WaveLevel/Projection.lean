module
public import Proofs.WaveLevel.Band

/-! Coercivity away from the single central coordinate of the physical system. -/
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

lemma eigen_law (he : U.Eigen X α) : Law U X (α • J g.Ω X) := by
  intro v
  rw [WaveQuasi.form,LevelInverse.apply,he,real_inner_smul_left]
  ring

lemma zero_law (he : U.Eigen X 0) : Law U X 0 := by
  simpa only [zero_smul] using eigen_law he

variable (W : U.Resolution)

def coef (i : ℕ) (Z : H g.Ω) := ⟪W.basis i,Z⟫

lemma remove (i : ℕ) (hx : Law U X F) :
    Law U (X - coef W i (J g.Ω X) • W.vec i)
      (F - coef W i F • W.basis i) := by
  have hv := Equation.sub hx (Equation.smul (eigen_law (W.eigen i)) (coef W i (J g.Ω X)))
  rw [W.mass,smul_smul,mul_comm,coef,← Equation.coef hx W] at hv
  exact hv

lemma remove_bound (i : ℕ) (F : H g.Ω) : ‖F - coef W i F • W.basis i‖ ≤ 2*‖F‖ := by
  apply (norm_sub_le ..).trans
  have hi := W.basis.orthonormal.norm_eq_one i
  rw [norm_smul,hi,mul_one,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl ((abs_real_inner_le_norm ..).trans (by rw [hi,one_mul]))

lemma off_center (hx : Law U X F)
    (he : ∀ j, j ≠ i → 2*γ ≤ |W.l j|) :
    γ*‖J g.Ω X - coef W i (J g.Ω X) • W.basis i‖ ≤ ‖F‖ := by
  have h₀ : ⟪W.basis i,J g.Ω (X - coef W i (J g.Ω X) • W.vec i)⟫ = 0 := by
    rw [map_sub,map_smul,W.mass,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,W.basis.orthonormal.norm_eq_one,one_pow,mul_one,coef,sub_self]
  have hh := Equation.lower (γ:=2*γ) (remove W i hx) W
    (fun j hj => he j (fun hh => hj (hh.symm ▸ h₀)))
  rw [map_sub,map_smul,W.mass] at hh
  linarith only [hh,remove_bound W i F]

lemma center_only (hx : Law U X 0) (hg : 0 < γ)
    (he : ∀ j, j ≠ i → 2*γ ≤ |W.l j|) :
    J g.Ω X = coef W i (J g.Ω X) • W.basis i := by
  have hh := off_center W hx he
  rw [norm_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hg))

lemma edges (hb : Band (g.eigenvalue h u) n γ ε) :
    ∀ j, j ≠ 2*n-1 → 2*γ ≤ |W.l j| := by
  intro j hj
  by_contra! hf
  rw [← W.level] at hf
  have hi := hb.unique (Nat.succ_pos j) hf.le
  omega

end Tangential.WaveLevel
