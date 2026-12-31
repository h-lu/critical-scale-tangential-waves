module
public import Proofs.Branch.Modes

/-! Inverse for the lower linearization with the two mass coordinates
fixed. The right hand side is projected off precisely those modes. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open MeasureTheory
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c c.LStar)

def resonance := (b.modeFunc 1).smulRight (b.modeVec 1) +
    (b.modeFunc (-1)).smulRight (b.modeVec (-1))
def offMode := ContinuousLinearMap.id ℝ _ - b.resonance
def augmented := b.J b.linePoint + b.resonance.comp b.R

lemma resonance_apply (x : H c.LStar) : b.resonance x =
    b.modeFunc 1 x • b.modeVec 1 + b.modeFunc (-1) x • b.modeVec (-1) := rfl
lemma augmented_apply (x : H c.LStar) : b.augmented x =
    b.J b.linePoint x + (b.phaseCoeff 1 x • b.modeVec 1 + b.phaseCoeff (-1) x • b.modeVec (-1)) := rfl

lemma mode_resonance {j : ℤ} (hj : j = 1 ∨ j = -1) (x : H c.LStar) :
    b.modeFunc j (b.resonance x) = b.modeFunc j x := by
  rcases hj with rfl | rfl <;> norm_num [resonance_apply,b.mode_pair]

lemma mode_augmented {j : ℤ} (hj : j = 1 ∨ j = -1) (x : H c.LStar) :
    b.modeFunc j (b.augmented x) = b.phaseCoeff j x := by
  change b.modeFunc j (b.J b.linePoint x + b.resonance (b.R x)) = _
  rw [map_add,b.mode_J hj,b.mode_resonance hj,zero_add]
  rfl

lemma mode_offMode {j : ℤ} (hj : j = 1 ∨ j = -1) (x : H c.LStar) :
    b.modeFunc j (b.offMode x) = 0 := by
  change b.modeFunc j (x-b.resonance x) = 0
  rw [map_sub,b.mode_resonance hj,sub_self]

lemma augmented_unit : IsUnit b.augmented := by
  apply unit_of_compact_difference
  · have hc := ((b.prod_compact b.linePoint).smul (2:ℝ)).sub (b.compact_R.clm_comp b.resonance)
    have he : (fun x => x - b.augmented x) =
        (2:ℝ) • (b.prod b.linePoint : H c.LStar → H c.LStar) - (b.resonance ∘ b.R) := by
      funext x
      change x - (b.J b.linePoint x + b.resonance (b.R x)) =
        (2:ℝ) • b.prod b.linePoint x - b.resonance (b.R x)
      rw [J_apply]; abel
    rw [he]
    exact hc
  intro x hx
  have hz (j : ℤ) (hj : j = 1 ∨ j = -1) : b.phaseCoeff j x = 0 := by
    rw [← b.mode_augmented hj,hx,map_zero]
  have h₁ := hz _ (Or.inl rfl)
  have h₂ := hz _ (Or.inr rfl)
  apply b.J_zero _ h₁ h₂
  simpa only [augmented_apply,h₁,h₂,zero_smul,zero_add,add_zero] using hx

def response := (ContinuousLinearEquiv.ofUnit b.augmented_unit.unit).symm.toContinuousLinearMap.comp
  b.offMode

lemma response_eq (x : H c.LStar) : b.augmented (b.response x) = b.offMode x :=
  (ContinuousLinearEquiv.ofUnit b.augmented_unit.unit).apply_symm_apply _

lemma phase_response {j : ℤ} (hj : j = 1 ∨ j = -1) (x : H c.LStar) :
    b.phaseCoeff j (b.response x) = 0 := by
  rw [← b.mode_augmented hj,b.response_eq,b.mode_offMode hj]

lemma J_response (x : H c.LStar) : b.J b.linePoint (b.response x) = b.offMode x := by
  simpa only [augmented_apply,b.phase_response (Or.inl rfl),b.phase_response (Or.inr rfl),
    zero_smul,zero_add,add_zero] using b.response_eq x

lemma response_J (x : H c.LStar) :
    b.response (b.J b.linePoint x) =
      x - (b.phaseCoeff 1 x • b.tone 1 + b.phaseCoeff (-1) x • b.tone (-1)) := by
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp b.augmented_unit).1
  rw [b.response_eq,offMode,sub_apply,ContinuousLinearMap.id_apply,b.resonance_apply,
    b.mode_J (Or.inl rfl),b.mode_J (Or.inr rfl),zero_smul,zero_smul,zero_add,sub_zero,
    map_sub,map_add,map_smul,map_smul]
  simp only [augmented_apply,b.J_tone (Or.inl rfl),b.J_tone (Or.inr rfl),b.phaseCoeff_tone]
  norm_num

end Tangential.Galerkin.Frame

