module
public import Proofs.PhaseDisk.Opening

/-! The regular augmented equation in the two Cartesian coordinates at zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar) (h : ActionData c F P)

open Switching.Low

def chart (a : Line) (p : Pt × H c.LStar) :=
  b.augmented p.2 - b.prod p.2 p.2 +
    ((ratio c p.1)^2-1) • b.angularOp p.2 -
    ((a (action p.1)*p.1.1) • b.modeVec 1 + (a (action p.1)*p.1.2) • b.modeVec (-1))

include h in
lemma ratio_zero : ratio c 0 = 1 := by
  rw [ratio,act_zero,h.localLaw.value,div_self h.lines.kStar_pos.ne']

include h in
lemma ratio_analytic (hz : action Z < c.jMax) : AnalyticAt ℝ (ratio c) Z :=
  ((h.k_analytic _ ⟨act _,hz⟩).comp (act_analytic Z)).div_const

include h in
lemma analytic {a : Line} (ha : AnalyticAt ℝ a 0) :
    AnalyticAt ℝ (chart b a) (0,0) := by
  let p : Pt × H c.LStar := (0,0)
  have hx := analytic_snd p
  have hz := analytic_fst p
  have he := ratio_analytic h (Z:=0) (act_zero.trans_lt h.maximum_pos)
  have hu : AnalyticAt ℝ a (action (0:Pt)) := act_zero.symm ▸ ha
  have hv := (hu.comp (act_analytic 0)).comp (f:=Prod.fst) (x:=p) hz
  have ht := (b.prod.analyticAt_bilinear _).comp (f:=fun q : Pt × H c.LStar => (q.2,q.2)) (hx.prod hx)
  exact ((((b.augmented.analyticAt _).comp (f:=Prod.snd) (x:=p) hx).sub ht).add
    ((((he.comp (f:=Prod.fst) (x:=p) hz).pow 2).sub analyticAt_const).smul ((b.angularOp.analyticAt _).comp (f:=Prod.snd) (x:=p) hx))).sub
      (((hv.mul ((analytic_fst (0:Pt)).comp (f:=Prod.fst) (x:=p) hz)).smul analyticAt_const).add
        ((hv.mul ((analytic_snd (0:Pt)).comp (f:=Prod.fst) (x:=p) hz)).smul analyticAt_const))

include h in
lemma derivative (a : Line) :
    HasFDerivAt (fun x => chart b a (0,x)) b.augmented 0 := by
  have he : (fun x => chart b a (0,x)) = fun x => b.augmented x - b.prod x x := by
    funext x
    simp [chart,ratio_zero h]
  rw [he]
  have hd := (b.prod.hasFDerivAt (x:=(0:H c.LStar))).clm_apply (hasFDerivAt_id (0:H c.LStar))
  simp only [id_eq,map_zero,ContinuousLinearMap.zero_comp,zero_add] at hd
  simpa only [sub_zero] using! b.augmented.hasFDerivAt.sub hd

include h in
lemma root {a : Line} (h₁ : b.phaseCoeff 1 (disk b Z-b.linePoint) = a (action Z)*Z.1)
    (h₂ : b.phaseCoeff (-1) (disk b Z-b.linePoint) = a (action Z)*Z.2)
    (hz : action Z < c.jMax) : chart b a (Z,disk b Z-b.linePoint) = 0 := by
  let y := disk b Z - b.linePoint
  have he := b.expand_equation y (ratio c Z) 1
  rw [one_smul,one_smul,one_smul,show b.linePoint + y = disk b Z from add_sub_cancel ..,
    solves b h hz] at he
  change b.phaseCoeff 1 y = _ at h₁
  change b.phaseCoeff (-1) y = _ at h₂
  change chart b a (Z,y) = 0
  simp only [chart,b.augmented_apply,h₁,h₂]
  rw [he]
  abel

end Tangential.PhaseDisk
