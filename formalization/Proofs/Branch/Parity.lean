module
public import Proofs.Branch.Complement

/-! Reflection and half-turn on the critical eigenspace. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c c.LStar) {u : Turn} {s t : ℝ}

structure Parity (u : Turn) (s t : ℝ) : Prop where
  cos : b.act u (b.tone 1) = s • b.tone 1
  sin : b.act u (b.tone (-1)) = t • b.tone (-1)
  first : s^2 = 1
  second : t^2 = 1

lemma act_linePoint (u : Turn) : b.act u b.linePoint = b.linePoint := by
  unfold linePoint
  rw [b.act_input]
  exact congrArg b.input (Subtype.ext (u.line c.w₀))

lemma parity_reverse : b.Parity .reverse 1 (-1) := by
  constructor
  · apply b.B_injective
    dsimp only
    rw [b.act_B,one_smul,b.tone_B]
    change stretch (-1) _ = _
    ext p
    simp [stretch_apply,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.c]
  · apply b.B_injective
    dsimp only
    rw [b.act_B,neg_one_smul,map_neg,FunLike.coe_neg,b.tone_B]
    ext p
    change stretch (-1) _ p = - _
    norm_num [stretch_apply,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.s,neg_div]
  · norm_num
  · norm_num

lemma parity_half : b.Parity (.rotate (c.LStar/2)) (-1) (-1) := by
  have he (z : ℝ) : Angle.freq c.LStar 1 * (z+c.LStar/2) =
      Angle.freq c.LStar 1 * z + Real.pi := by
    rw [mul_add,← mul_div_assoc,Angle.freq_mul b.pos]
    push_cast; ring
  have hn : Angle.freq c.LStar (-1) = -(Angle.freq c.LStar 1) := by simp [Angle.freq,neg_div]
  constructor
  · apply b.B_injective
    dsimp only
    rw [b.act_B,neg_one_smul,map_neg,FunLike.coe_neg,b.tone_B]
    ext p
    change shift (c.harmonic 1) (c.LStar/2) p = -c.harmonic 1 p
    simp [shift,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.c,he,neg_div]
  · apply b.B_injective
    dsimp only
    rw [b.act_B,neg_one_smul,map_neg,FunLike.coe_neg,b.tone_B]
    ext p
    change shift (c.harmonic (-1)) (c.LStar/2) p = -c.harmonic (-1) p
    norm_num [shift,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.s,hn,he,neg_div]
    left
    rw [← neg_add,Real.sin_neg,add_comm Real.pi,Real.sin_add_pi,neg_neg]
  · norm_num
  · norm_num

lemma mode_act {j : ℤ} (h : b.act u (b.tone j) = s • b.tone j)
    (hs : s^2 = 1) (x : H c.LStar) :
    b.modeFunc j (b.act u x) = s*b.modeFunc j x := by
  have ht : b.act u (b.modeVec j) = s • b.modeVec j := by
    rw [← b.R_tone,← b.act_R,h,map_smul]
  have he := b.act_inner u (b.modeVec j) x
  rw [ht,real_inner_smul_left] at he
  change ⟪b.modeVec j,b.act u x⟫ = s*⟪b.modeVec j,x⟫
  rw [← he,← mul_assoc,← sq,hs,one_mul]

lemma act_off (h : b.Parity u s t) (x : H c.LStar) :
    b.offMode (b.act u x) = b.act u (b.offMode x) := by
  change b.act u x - b.resonance (b.act u x) = b.act u (x-b.resonance x)
  rw [map_sub,resonance_apply,resonance_apply,b.mode_act h.cos h.first,b.mode_act h.sin h.second,
    map_add,map_smul,map_smul,← b.R_tone,← b.R_tone,← b.act_R,← b.act_R,h.cos,h.sin,
    map_smul,map_smul,smul_smul,smul_smul,mul_comm s,mul_comm t]

lemma act_response (h : b.Parity u s t) (x : H c.LStar) :
    b.response (b.act u x) = b.act u (b.response x) := by
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp b.augmented_unit).1
  rw [b.response_eq,b.act_off h,← b.J_response,augmented_apply,
    linePoint,b.act_J u (w:=b.lines.bottom c.LStar) (u.line c.w₀)]
  have hz (j : ℤ) (a : ℝ) (ha : a^2 = 1) (hh : b.act u (b.tone j) = a • b.tone j)
      (hj : j = 1 ∨ j = -1) : b.phaseCoeff j (b.act u (b.response x)) = 0 := by
    change b.modeFunc j (b.R _) = 0
    rw [b.act_R,b.mode_act hh ha]
    exact mul_eq_zero_of_right _ (b.phase_response hj x)
  rw [hz _ _ h.first h.cos (Or.inl rfl),hz _ _ h.second h.sin (Or.inr rfl)]
  simp

end Tangential.Galerkin.Frame

