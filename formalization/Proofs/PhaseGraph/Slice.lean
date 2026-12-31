module
public import Proofs.PhaseGraph.Seam

/-! Analyticity of the phase constraint in Cartesian coordinates away from zero. -/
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

lemma angular_pair (hz : 0 < action Z) :
    AnalyticAt ℝ (fun X => cos (angle X)) Z ∧ AnalyticAt ℝ (fun X => sin (angle X)) Z := by
  have ha := act_analytic Z
  have he : AnalyticAt ℝ (fun X => 2*action X) Z := analyticAt_const.mul ha
  have hp := mul_pos two_pos hz
  have hs := (analytic_pos_sqrt hp).comp (f:=fun X => 2*action X) (x:=Z) he
  have h₀ := (sqrt_pos.mpr hp).ne'
  have hv := ha.continuousAt.eventually (lt_mem_nhds hz)
  constructor
  · refine ((analytic_fst Z).div hs h₀).congr ?_
    filter_upwards [hv] with X hX
    have h : √(2*action X) * cos (angle X) = X.1 := congrArg Prod.fst (represent X)
    exact (div_eq_iff (sqrt_pos.mpr (mul_pos two_pos hX)).ne').mpr
      (h.symm.trans (mul_comm _ _))
  refine ((analytic_snd Z).div hs h₀).congr ?_
  filter_upwards [hv] with X hX
  have h : √(2*action X) * sin (angle X) = X.2 := congrArg Prod.snd (represent X)
  exact (div_eq_iff (sqrt_pos.mpr (mul_pos two_pos hX)).ne').mpr
    (h.symm.trans (mul_comm _ _))

def slice (X : Pt) := b.phaseCoeff (-1) (disk b X)

include h in
lemma slice_analytic (hz : action Z ∈ Ioo 0 c.jMax) : AnalyticAt ℝ (slice b) Z := by
  have ha := (center_analytic b h hz).comp (act_analytic Z)
  obtain ⟨h₁,h₂⟩ := angular_pair hz.1
  exact ((h₁.mul (((b.phaseCoeff (-1)).analyticAt _).comp ha)).add
    (h₂.mul (((b.phaseCoeff 1).analyticAt _).comp ha))).congr
      (Eventually.of_forall fun X => (PhaseDisk.right b (angle X) (center b (action X))).symm)

def chart (p : Pt × H c.LStar) :=
  b.equationMap (ratio c p.1) p.2 +
    (b.phaseCoeff (-1) p.2 - slice b p.1) • b.modeVec (-1)

include h in
lemma analytic (hz : action Z ∈ Ioo 0 c.jMax) (x : H c.LStar) :
    AnalyticAt ℝ (chart b) (Z,x) := by
  let p := (Z,x)
  have hx := analytic_snd p
  have hy := analytic_fst p
  have hr := (ratio_analytic h hz.2).comp (x:=p) (f:=Prod.fst) hy
  have hs := (slice_analytic b h hz).comp (x:=p) (f:=Prod.fst) hy
  have hk := (b.angularOp.analyticAt _).comp (x:=p) (f:=Prod.snd) hx
  have hp := (b.prod.analyticAt_bilinear _).comp
    (f:=fun q : Pt × H c.LStar => (q.2,q.2)) (hx.prod hx)
  exact ((hx.add (((hr.pow 2).sub analyticAt_const).smul hk)).sub hp).add
    (((((b.phaseCoeff (-1)).analyticAt _).comp (x:=p) (f:=Prod.snd) hx).sub hs).smul
      analyticAt_const)

end Tangential.PhaseGraph
