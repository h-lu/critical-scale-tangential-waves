module
public import Proofs.PhaseGraph.Linear

/-! Identification of the angular kernel in graph coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T L r : ℝ}
  {x y z : H T} {u v : Field}

variable (b : Frame c T) (d : Frame c L)

variable (hr : 0 < r) (he : r*L = T)

def axis (x : H T) := b.source (dy (b.B x))

lemma axis_value (hx : Core T (b.B x)) :
    (b.B (axis b x) : Field) = dy (b.B x) := by
  rw [axis,b.source_of_core hx.second,b.B_val]

lemma axis_field (hx : Core T (b.B x)) (r : ℝ) :
    dy (stretch r (b.B x)) = r • stretch r (b.B (axis b x)) := by
  rw [axis_value b hx,dy_stretch]

include hr he in
theorem span {F : ℝ → Field} {P : Line} (h : ActionData c F P)
    (hx : Core T (b.B x)) (hw : PositiveCell c.upper (stretch r (b.B x)))
    (hl : Least (stretch r (b.B x)) L) :
    op b r x y = 0 ↔ ∃ a : ℝ, y = a • axis b x := by
  obtain ⟨d⟩ := frame h.lines hl.1
  rw [kernel b d hr he hx,h.toValleyPath.repeat_kernel hw hl hl.1 hl.2.1,
    axis_field b hx]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a*r,b.B_injective ?_⟩
    rw [smul_smul,← map_smul] at ha
    simpa only [stretch_inv hr,map_smul] using! congrArg (stretch r⁻¹) ha
  rintro ⟨a,rfl⟩
  refine ⟨a/r,?_⟩
  simp only [map_smul,smul_smul,div_mul_cancel₀ _ hr.ne']
  rfl

end Tangential.PhaseGraph
