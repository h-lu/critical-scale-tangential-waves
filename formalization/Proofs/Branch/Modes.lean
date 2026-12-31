module
public import Proofs.Branch.Resonance
public import Proofs.Graph.Angular

/-! Real mass-orthonormal coordinates of the resonant pair. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open MeasureTheory Filter
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c c.LStar)

def linePoint := b.input (b.lines.bottom c.LStar)
def tone (j : ℤ) := b.input (b.lines.harmonicD j)
def modeVec (j : ℤ) := D.embed (b.lines.harmonicD j)
def modeFunc (j : ℤ) := innerSL ℝ (b.modeVec j)
def phaseCoeff (j : ℤ) := (b.modeFunc j).comp b.R

lemma linePoint_B : (b.B b.linePoint : Field) = liftLine c.w₀ := b.B_val _
lemma linePoint_eq : b.prod b.linePoint b.linePoint = b.linePoint := by
  unfold linePoint
  rw [b.prod_input]
  exact congrArg D.embed (Subtype.ext b.lines.positive_line.A_eq.symm)
lemma linePoint_K : b.angularOp b.linePoint = 0 := by
  rw [linePoint,b.angularOp_input,← map_zero D.embed]
  apply congrArg D.embed
  apply Subtype.ext
  change K (liftLine c.w₀) = 0
  simp [K]

lemma R_tone (j : ℤ) : b.R (b.tone j) = b.modeVec j := b.R_input _
lemma tone_B (j : ℤ) : (b.B (b.tone j) : Field) = c.harmonic j := b.B_val _
lemma J_tone {j : ℤ} (hj : j = 1 ∨ j = -1) : b.J b.linePoint (b.tone j) = 0 := by
  apply (b.J_input_iff _ _).mpr
  rw [Cells.Lines.bottom_val,Cells.U_w₀]
  exact b.lines.harmonic_kernel hj
lemma K_tone {j : ℤ} (hj : j = 1 ∨ j = -1) :
    b.angularOp (b.tone j) = c.a • b.modeVec j := by
  rw [tone,b.angularOp_input,modeVec,← map_smul]
  apply congrArg D.embed
  apply Subtype.ext
  change K (c.harmonic j) = c.a • c.harmonic j
  ext x
  simp only [K,Cells.harmonic,dy_tensor,Pi.neg_apply,tensor,Angle.dd,Pi.smul_apply,
    smul_eq_mul,b.lines.harmonic_resonant hj]
  ring

lemma mode_pair (i j : ℤ) : b.modeFunc i (b.modeVec j) = if i = j then 1 else 0 :=
  (pair_of_ae (D.ae (b.lines.harmonicD i)) (D.ae (b.lines.harmonicD j))).trans
    (b.lines.harmonic_pair i j)

lemma phaseCoeff_tone (i j : ℤ) : b.phaseCoeff i (b.tone j) = if i = j then 1 else 0 := by
  rw [phaseCoeff,ContinuousLinearMap.comp_apply,b.R_tone,b.mode_pair]

lemma mode_J {j : ℤ} (hj : j = 1 ∨ j = -1) (x : H c.LStar) :
    b.modeFunc j (b.J b.linePoint x) = 0 := by
  change ⟪b.modeVec j,b.J b.linePoint x⟫ = 0
  rw [← b.R_tone,b.J_green_right,b.J_tone hj,inner_zero_left]

lemma mode_K {j : ℤ} (hj : j = 1 ∨ j = -1) (x : H c.LStar) :
    b.modeFunc j (b.angularOp x) = c.a * b.phaseCoeff j x := by
  change ⟪b.modeVec j,b.angularOp x⟫ = c.a * ⟪b.modeVec j,b.R x⟫
  rw [← b.R_tone,← b.angular_green,b.K_tone hj,real_inner_smul_left,b.R_tone]

lemma phaseCoeff_pair (j : ℤ) (x : H c.LStar) :
    b.phaseCoeff j x = pair (some c.LStar) (b.B x) (c.harmonic j) := by
  rw [pair_comm]
  exact pair_of_ae (D.ae (b.lines.harmonicD j)) (b.R_ae x)

lemma J_zero {x : H c.LStar} (h : b.J b.linePoint x = 0)
    (h₁ : b.phaseCoeff 1 x = 0) (h₂ : b.phaseCoeff (-1) x = 0) : x = 0 := by
  have hv := b.J_kernel _ h
  rw [Cells.Lines.bottom_val,Cells.U_w₀] at hv
  rw [b.phaseCoeff_pair] at h₁ h₂
  apply b.B_injective
  dsimp only
  rw [map_zero]
  exact b.lines.harmonic_zero hv h₁ h₂

end Tangential.Galerkin.Frame

