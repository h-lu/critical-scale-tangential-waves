module
public import Proofs.PhaseDisk.Polar

/-! The two resonant coordinates under an arbitrary translation of the angle. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar)

def turn (α : ℝ) := b.act (.rotate (c.kStar⁻¹*α))

lemma translate (α : ℝ) (x : H c.LStar) :
    b.angles (turn b α x) = shift (b.angles x) α := by
  rw [turn,b.angles_eq,b.act_B,b.angles_eq]
  change stretch _ (shift _ _) = _
  ext p
  simp only [stretch_apply,shift,mul_add]
  rfl

lemma compose (α θ : ℝ) (x : H c.LStar) : turn b α (turn b θ x) = turn b (α+θ) x := by
  apply b.angles_inj
  rw [translate,translate,translate]
  ext p
  simp only [shift,add_assoc]

lemma zero (x : H c.LStar) : turn b 0 x = x := by
  apply b.angles_inj
  rw [translate]
  ext p; simp [shift]

lemma first (p : Pt) : b.angles (b.tone 1) p = c.φ p.1 * (cos p.2 / c.normalizer) := by
  rw [b.angles_eq,b.tone_B]
  simp only [stretch_apply,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.c,ite_eq_left
    (by decide : (0:ℤ) ≤ 1),b.lines.freq_one,mul_inv_cancel_left₀ b.lines.kStar_pos.ne']
  rfl

lemma second (p : Pt) : b.angles (b.tone (-1)) p = c.φ p.1 * (-sin p.2 / c.normalizer) := by
  have hn : Angle.freq c.LStar (-1) = -c.kStar := by
    rw [← b.lines.freq_one]; simp [Angle.freq,neg_div]
  rw [b.angles_eq,b.tone_B]
  simp only [stretch_apply,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.s,ite_eq_right
    (by decide : ¬ (0:ℤ) ≤ -1),hn,neg_mul,mul_inv_cancel_left₀ b.lines.kStar_pos.ne',sin_neg]
  simp [Cells.normalizer,Angle.scale]

lemma cos_turn (α : ℝ) :
    turn b α (b.tone 1) = cos α • b.tone 1 + sin α • b.tone (-1) := by
  apply b.angles_inj
  funext p
  rw [translate,map_add,map_smul,map_smul]
  simp only [shift,Pi.smul_apply,smul_eq_mul,Pi.add_apply,first,second,cos_add]
  ring

lemma sin_turn (α : ℝ) :
    turn b α (b.tone (-1)) = cos α • b.tone (-1) - sin α • b.tone 1 := by
  apply b.angles_inj
  funext p
  rw [translate,map_sub,map_smul,map_smul]
  simp only [shift,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,first,second,sin_add]
  ring

end Tangential.PhaseDisk
