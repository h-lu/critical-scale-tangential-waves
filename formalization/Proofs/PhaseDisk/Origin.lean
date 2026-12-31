module
public import Proofs.PhaseDisk.Chart

/-! Analyticity of the full translated wave as a function of both disk coordinates at the origin. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar) (h : ActionData c F P)

include h in
theorem analytic_zero : AnalyticAt ℝ (disk b) 0 := by
  obtain ⟨ht,a,ha,_,hp⟩ := opening b h
  obtain ⟨g,hg⟩ := implicit_chart (analytic b h ha) (by simp [chart])
    (derivative b h a) b.augmented_unit
  have he : Tendsto (fun Z => (Z,disk b Z-b.linePoint)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds ht
  have hs : ∀ᶠ Z in 𝓝 (0:Pt), action Z < c.jMax :=
    (approach.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h.maximum_pos)
  refine (hg.analytic.add (analyticAt_const (v:=b.linePoint))).congr ?_
  filter_upwards [he.eventually hg.unique,hp,hs] with Z hz hv hs'
  have hh : g Z = disk b Z-b.linePoint := hz (root b h hv.1 hv.2 hs')
  simp only [Pi.add_apply,hh,sub_add_cancel]

end Tangential.PhaseDisk
