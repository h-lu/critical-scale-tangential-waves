module
public import Proofs.ModeBounds.Metric

/-! Bounds on the differentiated drift, and stability of normal decay under the velocity operator. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

open SectionBlend SectionCut

variable (hg : g.Admissible) (v : ∀ n, SmallStep g (l n))
include hg v

lemma curvature_control :
    Control 0 (fun n p => g.curvature (l n * p.2)) :=
  (curvature_reg hg).vertical (fun n => (abs_of_pos (v n).pos).trans_le (v n).le)

lemma dev_control : Control 0 (fun n => dev g (l n)) := by
  have hr : Control 0 (fun n _ => 2*√(l n)) :=
    constants fun n => (abs_of_nonneg (by positivity)).trans_le (v n).root
  have hc : Control 0 (fun n p => SectionCut.clip (√(l n)/2*p.1)) :=
    SectionCut.clip_reg.horizontal fun n => by
      rw [abs_of_nonneg (by positivity)]
      linarith only [(v n).root]
  exact ((curvature_control hg v).mul hr).mul hc

lemma stretch_control : Control 0 (fun n => stretch g (l n)) :=
  (constants (v:=fun _ : ℕ => (1:ℝ)) (fun _ => by simp)).add (dev_control hg v)

lemma turn_control : Control 0 (fun n => turn g (l n)) := by
  have hd : Control 0 (fun n => dy (stretch g (l n))) :=
    fun k => (stretch_control hg v (k+1)).2.2
  have hi : Control 0 (fun n p => (stretch g (l n) p)⁻¹) := by
    apply SectionCut.compose (f:=fun x : ℝ => (1+x)⁻¹) (dev_control hg v)
      (isCompact_Icc (a:=-(1/2)) (b:=1/2)) (fun i p => abs_le.mp ((v i).small p))
    intro x hx
    exact (contDiffAt_const.add contDiffAt_id).inv (by dsimp; linarith [hx.1])
  exact hd.mul hi

omit v in
lemma fast_velocity (hh : 0 < h) (hr : TubeLap.Profile g h r) :
    fast h (TubeLap.B g h r) = turn g h * fast h r - dy (fast h r) - dy (fast h r) := by
  rw [dy_fast hr.smooth]
  funext p
  simp only [fast,Function.comp_apply,TubeLap.B,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hp : p.1 ∈ band h
  · rw [turn_eq hg hh hp]; ring
  rw [hr.zero (point h p) hp]; ring

lemma velocity (hr : ∀ n, TubeLap.Profile g (l n) (F n))
    (hj : Jets (fun n => fast (l n) (F n))) :
    Jets (fun n => fast (l n) (TubeLap.B g (l n) (F n))) := by
  have he (n : ℕ) := fast_velocity hg (v n).pos (hr n)
  simp only [he]
  exact ((hj.mul (turn_control hg v)).sub hj.tangent).sub hj.tangent

end Tangential.ModeBounds
