module
public import Proofs.PhaseDisk.Coordinates

/-! Lift the centered family at action j to the graph space on the critical cylinder. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar) (h : ActionData c F P)

def center (j : ℝ) := b.source (stretch c.kStar (c.F j))
def disk (Z : Pt) := turn b (angle Z) (center b (action Z))
def ratio (c : Cells) (Z : Pt) := c.k (action Z)/c.kStar

lemma center_zero : center b 0 = b.linePoint := by
  have he : stretch c.kStar (c.F 0) = liftLine c.w₀ := by simp [Cells.F]; rfl
  rw [center,he,← b.linePoint_B,b.source_of_image]
  rw [b.linePoint_B]
  exact (b.lines.bottom c.LStar).good

lemma disk_zero : disk b 0 = b.linePoint := by
  rw [disk,act_zero,center_zero,turn,b.act_linePoint]

include h

lemma core (hj : j ∈ Ico 0 c.jMax) : Core tau (c.F j) := by
  rcases hj.1.eq_or_lt with rfl|hp
  · simp only [Cells.F,ite_true]
    exact (h.lines.bottom tau).good
  exact (h.profile ⟨hp,hj.2⟩).1

lemma centered (hj : j ∈ Ico 0 c.jMax) : b.angles (center b j) = c.F j := by
  rw [center,b.source_of_core ((core h hj).stretch h.lines.critical_period),
    b.angles_eq,b.B_val]
  exact stretch_inv h.lines.kStar_pos _

lemma central (hj : j ∈ Ico 0 c.jMax) :
    b.equationMap (c.k j / c.kStar) (center b j) = 0 := by
  rcases hj.1.eq_or_lt with rfl|hp
  · rw [center_zero,Frame.equationMap,b.principal_apply,b.linePoint_K,b.linePoint_eq]
    simp
  have hi : j ∈ Ioo 0 c.jMax := ⟨hp,hj.2⟩
  rw [← b.angles_eqn (h.k_pos hi),centered b h hj]
  exact (h.profile hi).2

lemma value (hj : j ∈ Ico 0 c.jMax) (α : ℝ) :
    disk b (polar j α) = turn b α (center b j) := by
  rcases hj.1.eq_or_lt with rfl|hp
  · simp [polar,disk_zero,center_zero,turn,b.act_linePoint]
  apply b.angles_inj
  rw [disk,act_eq hj.1,translate,translate,centered b h hj]
  apply shift_period (core h hj).period
  apply unique hp
  have he := represent (polar j α)
  rwa [act_eq hj.1] at he

lemma read (hj : j ∈ Ico 0 c.jMax) (α : ℝ) :
    b.angles (disk b (polar j α)) = shift (c.F j) α := by
  rw [value b h hj,translate,centered b h hj]

lemma solves (hz : action Z < c.jMax) :
    b.equationMap (ratio c Z) (disk b Z) = 0 := by
  rw [disk,ratio,equation,central b h ⟨act _,hz⟩,map_zero]

end Tangential.PhaseDisk
