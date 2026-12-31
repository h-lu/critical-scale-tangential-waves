module
public import Proofs.Action.Trace

/-! A rank-one correction on odd functions, implemented on the full
graph space with identity on the even complement. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open scoped RealInnerProductSpace
variable {c : Cells} {T : ℝ} (b : Frame c T) {x y z f : H T}

def oddPart := ContinuousLinearMap.id ℝ (H T) - b.evenPart

lemma oddPart_apply (y : H T) : b.oddPart y = y-b.evenPart y := rfl

lemma oddPart_odd (y : H T) : b.act .reverse (b.oddPart y) = -b.oddPart y := by
  rw [oddPart_apply,map_sub,b.evenPart_fixed,evenPart_apply]
  module

lemma oddPart_fixed (h : b.act .reverse y = -y) : b.oddPart y = y := by
  rw [oddPart_apply,evenPart_apply,h,add_neg_cancel,smul_zero,sub_zero]

lemma odd_B (h : b.act .reverse y = -y) (s t : ℝ) : b.B y (s,-t) = -b.B y (s,t) := by
  have he := b.act_B .reverse y
  rw [h,map_neg] at he
  simpa only [Turn.field,stretch_apply,neg_one_mul,neg_apply]
    using congrFun he.symm (s,t)

lemma odd_of_B (h : ∀ s t, b.B y (s,-t) = -b.B y (s,t)) : b.act .reverse y = -y := by
  apply b.B_injective
  dsimp only
  rw [b.act_B,map_neg]
  ext ⟨s,t⟩
  simp only [Turn.field,stretch_apply,neg_one_mul,neg_apply,h]

def oddOp (x z : H T) : H T →L[ℝ] H T :=
  ContinuousLinearMap.id ℝ _ - (2:ℝ) • b.oddPart.comp (b.prod x) +
    (innerSL ℝ z).smulRight (b.R z)

lemma oddOp_apply (x z y : H T) :
    b.oddOp x z y = y - (2:ℝ) • b.oddPart (b.prod x y) + ⟪z,y⟫ • b.R z := rfl

lemma oddOp_compact (x z : H T) : IsCompactOperator (fun y => y-b.oddOp x z y) := by
  let a := (2:ℝ) • b.oddPart.comp (b.prod x)
  let m := (innerSL ℝ z).smulRight (b.R z)
  have ha : IsCompactOperator a := ((b.prod_compact x).clm_comp b.oddPart).smul (2:ℝ)
  have hm : IsCompactOperator m := (compact_from_finite
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (b.R z))).comp_clm (innerSL ℝ z)
  have he : (fun y => y-b.oddOp x z y) = (a : H T → H T) - m := by
    funext y
    change y-(y-a y+m y) = a y-m y
    abel
  rw [he]
  exact ha.sub hm

lemma oddOp_reduce (hx : b.act .reverse x = x) (hz : b.act .reverse z = -z)
    (hz' : z ≠ 0) (hj : b.J x z = 0)
    (hf : b.act .reverse f = -f) (ho : ⟪f,b.R z⟫ = 0) (he : b.oddOp x z y = f) :
    b.act .reverse y = -y ∧ b.J x y = f ∧ ⟪z,y⟫ = 0 := by
  rw [oddOp_apply] at he
  have hy : b.act .reverse y = -y := by
    have e : y = f - ⟪z,y⟫ • b.R z + (2:ℝ) • b.oddPart (b.prod x y) := by
      rw [← he]; abel
    conv_lhs => rw [e]
    rw [map_add,map_sub,map_smul,map_smul,← b.act_R,hz,map_neg,hf,b.oddPart_odd]
    simp only [smul_neg]
    rw [← he]
    abel
  rw [b.oddPart_fixed (show b.act .reverse (b.prod x y) = -b.prod x y by
    rw [← b.act_prod,hx,hy,map_neg]),← J_apply] at he
  rw [← he,inner_add_left,b.J_green,hj,inner_zero_right,zero_add,real_inner_smul_left] at ho
  have hn : b.R z ≠ 0 := fun e => hz' (b.R_injective (e.trans (map_zero _).symm))
  have hh := (mul_eq_zero.mp ho).resolve_right (mt inner_self_eq_zero.mp hn)
  rw [hh,zero_smul,add_zero] at he
  exact ⟨hy,he,hh⟩

end Tangential.Galerkin.Frame
