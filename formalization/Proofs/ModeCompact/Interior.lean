module
public import Proofs.ModePeak.Uniform

/-! Interior interpolation on arbitrary small scales using the existing planar first derivative estimates. -/
@[expose] public noncomputable section
namespace Tangential.ModeCompact
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup SmoothLimit

variable {F G : Solutions} {f u v : Field} {r K M ε : ℝ} {p : Pt}

lemma derivative_bound (hf : ContDiff ℝ 2 f) (hM : 0 < M) (hK : 0 ≤ K)
    (hb : ∀ x, dist x p ≤ 1 → |f x| ≤ M ∧ |lap f x| ≤ K*M) :
    |dx f p| ≤ (3+K)*M ∧ |dy f p| ≤ (3+K)*M := by
  have hs : ContDiff ℝ 2 (M⁻¹ • f) := hf.const_smul M⁻¹
  have h₁ : Uniform (square p 1) (M⁻¹ • f) 1 := fun x hx =>
    ModePeak.divide (v:=M) (abs_pos.mpr hM.ne') (by
      rw [abs_of_pos hM,mul_one]; exact (hb x (Layer.Model.dist_square hx)).1)
  have h₂ : Uniform (square p 1) (lap (M⁻¹ • f)) K := by
    rw [lap_smul]
    exact fun x hx => ModePeak.divide (v:=M) (abs_pos.mpr hM.ne') (by
      rw [abs_of_pos hM,mul_comm]; exact (hb x (Layer.Model.dist_square hx)).2)
  have hx := local_dx_bound hs zero_le_one hK h₁ h₂
  have hy := local_dy_bound hs zero_le_one hK h₁ h₂
  rw [dx_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hM,inv_mul_le_iff₀ hM] at hx
  rw [dy_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hM,inv_mul_le_iff₀ hM] at hy
  constructor <;> linarith only [hx,hy]

lemma interpolate (hf : ContDiff ℝ 2 f) (hr : 0 < r) (hK : 0 ≤ K)
    (hb : ∀ x, dist x p ≤ r → |f x| ≤ r^2 ∧ |lap f x| ≤ K) :
    |dx f p| ≤ (3+K)*r ∧ |dy f p| ≤ (3+K)*r := by
  have ht : ∀ x, dist x (0:Pt) ≤ 1 →
      |lens p r f x| ≤ r^2 ∧ |lap (lens p r f) x| ≤ K*r^2 := by
    intro x hx
    have he : dist (Blowup.move p r x) p ≤ r := by
      rw [dist_zero_right] at hx
      rw [Blowup.move,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hx
    refine ⟨(hb _ he).1,?_⟩
    rw [lens_lap hf,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm K]
    exact mul_le_mul_of_nonneg_left (hb _ he).2 (sq_nonneg _)
  have he := derivative_bound (lens_smooth hf p r) (sq_pos_of_pos hr) hK ht
  rw [lens_x (hf.differentiable (by simp)),lens_y (hf.differentiable (by simp))] at he
  simp only [Pi.smul_apply,smul_eq_mul,lens,Function.comp_apply,Blowup.move,smul_zero,add_zero,
    abs_mul,abs_of_pos hr] at he
  constructor <;> apply le_of_mul_le_mul_left _ hr <;> linarith only [he]

end Tangential.ModeCompact
