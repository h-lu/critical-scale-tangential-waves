module
public import Proofs.PhaseGraph.Slice

/-! The Cartesian implicit equation on the positive real ray. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} 
  {Z : Pt} {j α θ s t T r : ℝ} {x y : H c.LStar} {W : Field}
open PhaseDisk

variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma square (x : H c.LStar) :
    HasFDerivAt (fun y => b.prod y y) ((2:ℝ) • b.prod x) x := by
  have hd := b.prod.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have he : b.prod x ∘L ContinuousLinearMap.id ℝ _ + b.prod.flip x = (2:ℝ) • b.prod x := by
    apply ContinuousLinearMap.ext
    intro y
    change b.prod x y + b.prod y x = (2:ℝ) • b.prod x y
    rw [b.prod_comm y x,two_smul]
  rw [← he]
  exact hd

lemma differential (Z : Pt) (x : H c.LStar) :
    HasFDerivAt (fun y => chart b (Z,y)) (pin b (ratio c Z) x (b.modeVec (-1))) x := by
  have hs := (((b.phaseCoeff (-1)).hasFDerivAt (x:=x)).sub_const (slice b Z)).smul_const
    (b.modeVec (-1))
  have hd := ((b.principal (ratio c Z)).hasFDerivAt.sub (square b x)).add hs
  unfold pin op
  exact hd

include h

lemma root (hz : action Z < c.jMax) : chart b (Z,disk b Z) = 0 := by
  simp only [chart,slice,solves b h hz,sub_self,zero_smul,zero_add]

theorem analytic_ray (hj : j ∈ Ioo 0 c.jMax) :
    AnalyticAt ℝ (disk b) (polar j 0) := by
  have he := act_eq hj.1.le 0
  have hv : disk b (polar j 0) = center b j := by rw [value b h (Ioo_subset_Ico_self hj),zero]
  have hm : action (polar j 0) ∈ Ioo 0 c.jMax := he.symm ▸ hj
  have hp : IsUnit (pin b (ratio c (polar j 0)) (center b j) (b.modeVec (-1))) := by
    rw [ratio,he]
    exact pinned b h hj
  obtain ⟨q,hq⟩ := implicit_chart (analytic b h hm (center b j))
    (by rw [← hv,root b h hm.2]) (differential b _ _) hp
  refine hq.analytic.congr ?_
  have ht := (tendsto_id.prodMk_nhds (approach_center b h hj)).eventually hq.unique
  filter_upwards [ht,(act_analytic _).continuousAt.eventually (gt_mem_nhds hm.2)] with X hx he'
  exact hx (root b h he')

end Tangential.PhaseGraph
