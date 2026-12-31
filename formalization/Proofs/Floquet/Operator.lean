module
public import Proofs.Floquet.Space

/-! Periodic gauge for a real potential and arbitrary real angular
shift. The graph operator uses one fixed positive mass shift. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Galerkin WithLp TauCeti
open scoped InnerProductSpace ComplexConjugate
variable {T : ℝ} {c : Cells} (b : Frame c T) (w : H T) (k : ℝ)

def R := b.R.complexifyL2
def Z := b.Y.complexifyL2
def J := (b.J w).complexifyL2
def offset := 2*‖b.B w‖

def op : Space T →L[ℂ] Space T :=
  J b w + (↑(k^2+offset b w) : ℂ) • R b - (↑(2*k) * Complex.I) • Z b

lemma op_apply (x : Space T) :
    op b w k x = J b w x + (↑(k^2+offset b w) : ℂ) • R b x - (↑(2*k)*Complex.I) • Z b x := rfl

lemma inj_R : Function.Injective (R b) := complexify_injective b.R_injective
lemma compact_R : IsCompactOperator (R b) := compact_complexify b.compact_R
lemma compact_Z : IsCompactOperator (Z b) := compact_complexify b.compact_Y

lemma green (x y : Space T) : ⟪op b w k x,R b y⟫_ℂ = ⟪R b x,op b w k y⟫_ℂ := by
  have h₁ : ⟪J b w x,R b y⟫_ℂ = ⟪R b x,J b w y⟫_ℂ := symmetric (b.J_green w) x y
  have h₂ : ⟪Z b x,R b y⟫_ℂ = -⟪R b x,Z b y⟫_ℂ := skew b.Y_skew x y
  rw [op_apply,op_apply,inner_sub_left,inner_add_left,inner_smul_left,inner_smul_left,
    inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,h₁,h₂,map_mul,
    Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

lemma J_estimate (x : Space T) :
    ‖R b x‖^2 + ‖Z b x‖^2 ≤ (⟪R b x,J b w x⟫_ℂ).re + offset b w * ‖R b x‖^2 := by
  rw [show ⟪R b x,J b w x⟫_ℂ = ⟪J b w x,R b x⟫_ℂ from (symmetric (b.J_green w) x x).symm]
  simp only [R,Z,J,offset,complexification_re_inner,complexification_norm_sq_eq,
    ContinuousLinearMap.ofLp_complexifyL2_apply,ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im]
  linarith only [b.J_bound w x.ofLp.re,b.J_bound w x.ofLp.im]

lemma op_re (x : Space T) : (⟪R b x,op b w k x⟫_ℂ).re =
    (⟪R b x,J b w x⟫_ℂ).re + (k^2+offset b w)*‖R b x‖^2 +
      2*k*(⟪R b x,Z b x⟫_ℂ).im := by
  rw [op_apply,inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow]
  ring

lemma lower (x : Space T) : ‖R b x‖^2 ≤ (⟪R b x,op b w k x⟫_ℂ).re := by
  rw [op_re]
  have hh := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (R b x) (Z b x))
  have hk := mul_le_mul_of_nonneg_left hh (abs_nonneg k)
  rw [← abs_mul] at hk
  have hs := sq_nonneg (|k| * ‖R b x‖ - ‖Z b x‖)
  rw [sub_sq,mul_pow,sq_abs] at hs
  linarith only [J_estimate b w x,(abs_le.mp hk).1,hs]

lemma compact_difference : IsCompactOperator (fun x => x-op b w k x) := by
  have hj : IsCompactOperator (fun x => x - J b w x) := by
    have h : IsCompactOperator ((1 : H T →L[ℝ] H T) - b.J w) := by
      have he : (1 : H T →L[ℝ] H T) - b.J w = (2:ℝ) • b.prod w := sub_sub_cancel ..
      rw [he]
      exact (b.prod_compact w).smul (2:ℝ)
    have he : (fun x => x - J b w x) =
        ⇑(((1 : H T →L[ℝ] H T) - b.J w).complexifyL2) := by
      funext x
      apply ext <;> simp [J]
    rw [he]
    exact compact_complexify h
  have he : (fun x => x-op b w k x) = (fun x => x-J b w x) -
      (↑(k^2+offset b w) : ℂ) • ⇑(R b) + (↑(2*k)*Complex.I) • ⇑(Z b) := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,op_apply]
    abel
  rw [he]
  exact (hj.sub ((compact_R b).smul _)).add ((compact_Z b).smul _)

lemma bijective : Function.Bijective (op b w k) := by
  let K := (1 : Space T →L[ℂ] Space T) - op b w k
  have h : IsCompactOperator K := compact_difference b w k
  rcases h.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α:=ℂ)) with he|he
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have hh : x - op b w k x = (1:ℂ) • x := hx.apply_eq_smul
    rw [one_smul,sub_eq_self] at hh
    have hl := lower b w k x
    rw [hh,inner_zero_right,Complex.zero_re] at hl
    have hz : R b x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _)))
    exact (hx.2 (inj_R b (hz.trans (map_zero _).symm))).elim
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  change IsUnit (algebraMap ℂ (Space T →L[ℂ] Space T) 1 - K) at he
  simpa [K] using he

end Tangential.Floquet
