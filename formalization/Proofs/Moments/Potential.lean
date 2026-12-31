module
public import Proofs.Moments.Jet

/-! Potential equation after the simultaneous normalization, and the
first five moments of -ΓV. -/
public noncomputable section
namespace Tangential.Cells.Lines
open Set Moments
open scoped ContDiff
variable {c : Cells} (hc : c.Lines)
include hc

lemma V_even : EvenSmooth c.V := by
  rw [V_scale]
  exact (show EvenSmooth c.upper from hc.isUpper.axial).rescale _ _

lemma V_zero : c.V 0 = 1 := by
  rw [V,zero_div,show 2*c.upper 0 = c.v₀ from rfl,div_self hc.v₀_pos.ne']

lemma V_min (s : ℝ) : 1 ≤ c.V s := by
  rw [← hc.V_zero,V,V,zero_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc.isUpper.minimum _) (by norm_num))
    hc.v₀_pos.le

lemma V_eq : deriv (deriv c.V) =
    (1/2:ℝ) • (c.V*c.V) - (2/c.v₀^3) • (fun s : ℝ => s^2) := by
  rw [V_scale,deriv_scaleLine,deriv_scaleLine]
  ext s
  simp only [scaleLine,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  have he := hc.1.2.1 (c.unitScale*s)
  rw [show deriv (deriv c.upper) (c.unitScale*s) =
    c.upper (c.unitScale*s)^2 - (c.unitScale*s)^2 by linarith only [he]]
  have h := hc.v₀_pos
  rw [mul_pow,hc.unitScale_sq,mul_assoc ((2:ℝ)*_) c.unitScale c.unitScale,← sq,hc.unitScale_sq]
  field_simp

lemma V_d2 (s : ℝ) : deriv (deriv c.V) s = c.V s^2/2 - 2*s^2/c.v₀^3 := by
  rw [hc.V_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma V_m₀ : m c.V 0 = 1 := hc.V_zero
lemma V_m₁ : m c.V 1 = -1/2 := by
  have he := m_d2 hc.V_even 0
  rw [m_zero,hc.V_d2,hc.V_zero] at he
  norm_num at he
  linarith only [he]

lemma V_rec (n : ℕ) :
    -(2*(n+1:ℝ)+1) * m c.V (n+2) = (1/2) * m (c.V*c.V) (n+1) -
       2/c.v₀^3 * (if n = 0 then -2 else 0) := by
  have h := hc.V_even
  have hx : EvenSmooth (fun s => s^2) := axial_fst_sq
  have he := m_d2 h (n+1)
  rw [hc.V_eq,m_sub ((h.mul h).smul _) (hx.smul _),m_smul (h.mul h),m_smul hx,m_x2,
    Nat.cast_succ] at he
  exact he.symm

lemma V_m₂ : -m c.V 2 = (4/c.v₀^3-1/2)/3 := by
  have he := hc.V_rec 0
  rw [prod_one hc.V_even hc.V_even,hc.V_m₀,hc.V_m₁] at he
  norm_num at he
  linear_combination he / 3

lemma V_m₃ : -m c.V 3 = (1/4+m c.V 2)/5 := by
  have he := hc.V_rec 1
  rw [prod_two hc.V_even hc.V_even,hc.V_m₀,hc.V_m₁] at he
  norm_num at he
  linarith only [he]

lemma V_m₄ : -m c.V 4 = (-3*m c.V 2/2+m c.V 3)/7 := by
  have he := hc.V_rec 2
  rw [prod_three hc.V_even hc.V_even,hc.V_m₀,hc.V_m₁] at he
  norm_num at he
  linarith only [he]

lemma V_m₅ : -m c.V 5 = (-2*m c.V 3+3*m c.V 2^2+m c.V 4)/9 := by
  have he := hc.V_rec 3
  rw [prod_four hc.V_even hc.V_even,hc.V_m₀,hc.V_m₁] at he
  norm_num at he
  linarith only [he]


lemma U_m (n : ℕ) : m (-Gamma c.V) n = -m c.V (n+1) := by
  rw [m_neg hc.V_even.gamma,m_next]

/-- The two strict rational bounds from Appendix A. Using
t(t-2/5)² and (t²-11t/10+4/25)² avoids a determinant computation. -/
lemma central_bounds : 1/12 < -m c.V 2 ∧ -m c.V 2 < 1/10 := by
  have h := hc.potential_complete
  have g := hc.V_even.gamma.neg
  let u := -Gamma c.V
  have h₁ : 0 ≤ (-(2:ℝ)/5)^2*m u 1 + 2*1*(-2/5)*m u 2 + 1^2*m u 3 :=
    h.shifted_square g 1 (-2/5)
  have h₂ : 0 ≤ (4/25:ℝ)^2*m u 0 + 2*(-11/10)*(4/25)*m u 1 +
      ((-11/10)^2+2*1*(4/25))*m u 2 + 2*1*(-11/10)*m u 3 + 1^2*m u 4 :=
    h.quadratic_square g 1 (-11/10) (4/25)
  have h₃ : 0 ≤ m u 2 := h 2 0 le_rfl
  dsimp only [u] at h₁ h₂ h₃
  simp only [hc.U_m,Nat.reduceAdd] at h₁ h₂ h₃
  have h₄ : -m c.V 2 ≤ 1/4 := by linarith only [hc.V_m₃,h₃]
  constructor
  · linarith only [h₁,hc.V_m₃,hc.V_m₄]
  by_contra! he
  linarith only [h₂,hc.V_m₁,hc.V_m₃,hc.V_m₄,hc.V_m₅,he,
    mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr he)]

lemma slope_bounds : 3/4 < 4/c.v₀^3 ∧ 4/c.v₀^3 < 4/5 := by
  constructor <;> linarith only [hc.V_m₂,hc.central_bounds.1,hc.central_bounds.2]

lemma V_linear (s : ℝ) : Real.sqrt (3*s^2/4) ≤ c.V s := by
  have hv := hc.v₀_pos
  have h1 : (3:ℝ)/4 * s^2 ≤ (4/c.v₀^3)*s^2 :=
    mul_le_mul_of_nonneg_right hc.slope_bounds.1.le (sq_nonneg s)
  have h2 : (c.unitScale*s)^2 ≤ c.upper (c.unitScale*s)^2 := by
    rw [← sq_abs (c.unitScale*s)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.isUpper.above _).le _
  rw [Real.sqrt_le_iff]
  refine ⟨zero_le_one.trans (hc.V_min _),?_⟩
  rw [V_scale,scaleLine,mul_pow]
  rw [mul_pow,hc.unitScale_sq] at h2
  calc
    _ ≤ (4/c.v₀^3)*s^2 := by linarith only [h1]
    _ = (2*c.v₀⁻¹)^2 * (c.v₀⁻¹*s^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end Tangential.Cells.Lines
