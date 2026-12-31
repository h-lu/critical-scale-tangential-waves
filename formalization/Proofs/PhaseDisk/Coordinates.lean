module
public import Proofs.PhaseDisk.Rotation

/-! Orthogonal coordinates of the translated disk and the equation on the fixed graph. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar)

lemma pull (α : ℝ) (x y : H c.LStar) :
    ⟪b.R y,b.R (turn b α x)⟫ = ⟪b.R (turn b (-α) y),b.R x⟫ := by
  have he : turn b (-α) (turn b α x) = x := by rw [compose,neg_add_cancel,zero]
  have hi := b.act_inner (.rotate (c.kStar⁻¹*(-α))) (b.R y) (b.R (turn b α x))
  rw [← b.act_R,← b.act_R] at hi
  exact hi.symm.trans (congrArg (fun z => ⟪b.R (turn b (-α) y),b.R z⟫) he)

lemma coord (i : ℤ) (x : H c.LStar) : b.phaseCoeff i x = ⟪b.R (b.tone i),b.R x⟫ := by
  rw [b.R_tone]
  rfl

lemma left (α : ℝ) (x : H c.LStar) : b.phaseCoeff 1 (turn b α x) =
    cos α * b.phaseCoeff 1 x - sin α * b.phaseCoeff (-1) x := by
  rw [coord,pull,cos_turn,cos_neg,sin_neg,map_add,map_smul,map_smul,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,coord,coord,neg_mul,sub_eq_add_neg]

lemma right (α : ℝ) (x : H c.LStar) : b.phaseCoeff (-1) (turn b α x) =
    cos α * b.phaseCoeff (-1) x + sin α * b.phaseCoeff 1 x := by
  rw [coord,pull,sin_turn,cos_neg,sin_neg,map_sub,map_smul,map_smul,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,coord,coord,neg_mul,sub_neg_eq_add]

lemma equation (α r : ℝ) (x : H c.LStar) : b.equationMap r (turn b α x) =
    turn b α (b.equationMap r x) := by
  rw [turn,Frame.equationMap,Frame.equationMap,b.principal_apply,b.principal_apply,
    b.act_prod,b.act_angular,map_sub,map_add,map_smul]

lemma bound (α : ℝ) (x : H c.LStar) :
    ‖turn b α x - b.linePoint‖ = ‖x - b.linePoint‖ := by
  rw [turn,← b.act_norm (.rotate (c.kStar⁻¹*α)) (x-b.linePoint),
    map_sub,b.act_linePoint]

end Tangential.PhaseDisk
