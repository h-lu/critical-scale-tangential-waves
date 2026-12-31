module
public import Proofs.PhaseGraph.Ray

/-! Analyticity on the entire Cartesian disk and equivariance under the angle action. -/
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

open Switching.Low

def spin (α : ℝ) (Z : Pt) : Pt :=
  (cos α*Z.1 - sin α*Z.2, sin α*Z.1 + cos α*Z.2)

lemma spin_polar (α j θ : ℝ) : spin α (polar j θ) = polar j (α+θ) := by
  simp only [spin,polar,Prod.smul_mk,smul_eq_mul,cos_add,sin_add]
  congr 1 <;> ring

lemma spin_act (α : ℝ) (Z : Pt) : action (spin α Z) = action Z := by
  conv_lhs => rw [← represent Z,spin_polar,act_eq (act _)]

lemma spin_analytic (α : ℝ) (Z : Pt) : AnalyticAt ℝ (spin α) Z :=
  ((analyticAt_const.mul (analytic_fst Z)).sub (analyticAt_const.mul (analytic_snd Z))).prod
    ((analyticAt_const.mul (analytic_fst Z)).add (analyticAt_const.mul (analytic_snd Z)))

include h

lemma equivariant (hz : action Z < c.jMax) (α : ℝ) :
    disk b (spin α Z) = turn b α (disk b Z) := by
  conv_lhs => rw [← represent Z,spin_polar,value b h ⟨act _,hz⟩]
  exact (compose b _ _ _).symm

theorem disk_analytic (hz : action Z < c.jMax) : AnalyticAt ℝ (disk b) Z := by
  rcases (act Z).eq_or_lt with he|hp
  · rw [origin.mp he.symm]
    exact analytic_zero b h
  let α := angle Z
  have ha : spin (-α) Z = polar (action Z) 0 := by
    conv_lhs => rw [← represent Z,spin_polar,show -α+angle Z = 0 from neg_add_cancel _]
  have ht : AnalyticAt ℝ (disk b) (spin (-α) Z) := by
    rw [ha]
    exact analytic_ray b h ⟨hp,hz⟩
  refine (((turn b α).analyticAt _).comp (ht.comp (spin_analytic (-α) Z))).congr ?_
  filter_upwards [(act_analytic _).continuousAt.eventually (gt_mem_nhds hz)] with X hx
  simp only [Function.comp_apply,equivariant b h hx,compose,add_neg_cancel,zero]

theorem disk_core (hz : action Z < c.jMax) : Core c.LStar (b.B (disk b Z)) := by
  rw [disk,turn,b.act_B]
  exact (center_core b h ⟨act _,hz⟩).rotate _

end Tangential.PhaseGraph
