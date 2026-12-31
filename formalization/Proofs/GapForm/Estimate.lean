module
public import Proofs.GapForm.Band

/-! Quadratic control of compression by the relative Hilbert norm of the source. -/
@[expose] public noncomputable section
namespace Tangential.GapForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {D : Jet → Prop} {m q p : Jet → ℝ} {φ v : Jet} {e γ : ℝ} {j : ℕ}


open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x u : H}

lemma mass_expansion (y x : H) (t : ℝ) :
    ‖y + t • x‖^2 = ‖y‖^2 + 2*t*⟪y,x⟫ + t^2*‖x‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma mixed (he : 0 ≤ e) (h : ‖u‖^2 ≤ e^2 * ‖x‖^2) (y : H) (t : ℝ) :
    2*t*⟪y,u⟫ ≤ e*(‖y‖^2 + t^2*‖x‖^2) := by
  have hl : ‖u‖ ≤ e*‖x‖ := le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)
  have hi := (abs_real_inner_le_norm y u).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg y))
  calc
    _ ≤ 2*|t| *(‖y‖*(e*‖x‖)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ _ := by
      have hh := mul_nonneg he (sq_nonneg (‖y‖ - |t| *‖x‖))
      rw [sub_sq,mul_pow,sq_abs] at hh
      linarith only [hh]

lemma estimate (he : 0 ≤ e) (h : ‖u‖^2 ≤ e^2 * ‖x‖^2) (y : H) (t : ℝ) :
    2*t*⟪y,u⟫ + t^2*⟪x,u⟫ ≤ e*(‖y‖^2 + 2*t^2*‖x‖^2) := by
  have hi : ⟪x,u⟫ ≤ e*‖x‖^2 := by linarith only [mixed he h x 1]
  linarith only [mixed he h y t,mul_le_mul_of_nonneg_left hi (sq_nonneg t)]

end Tangential.GapForm
