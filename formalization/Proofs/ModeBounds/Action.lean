module
public import Proofs.ModeBounds.Velocity

/-! The action only needs a linear upper bound on the potential and no derivative bound on it. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

open SectionBlend SectionCut

def window (g : Geometry) (h : ℝ) (V : Field) : Field :=
  {p : Pt | p.1 ∈ band h}.indicator (V ∘ chart g h ∘ point h)

lemma window_bound (hb : Setup g h R) (hv : Walls g h V c C) (hC : 0 < C) (p : Pt) :
    |window g h V p| ≤ C * (1+|p.1|) := by
  by_cases hp : p.1 ∈ band h
  · rw [window,indicator_of_mem (show p ∈ {q : Pt | q.1 ∈ band h} from hp)]
    exact hv.upper (point h p) (band_in hb hp)
  rw [window,indicator_of_notMem (show p ∉ {q : Pt | q.1 ∈ band h} from hp),abs_zero]
  positivity

lemma fast_action (hg : g.Admissible) (hh : 0 < h) (hr : TubeLap.Profile g h r) (V : Field) :
    fast h (TubeLap.D g h V r) =
      turn g h * dy (fast h r) - dy (dy (fast h r)) -
        stretch g h * (stretch g h * dx (dx (fast h r))) -
        stretch g h * ((fun _ => h) * ((fun p : Pt => g.curvature (h*p.2)) * dx (fast h r))) +
        stretch g h * (stretch g h * (window g h V * fast h r)) := by
  rw [dyy_fast hr.smooth,dy_fast hr.smooth,dx_fast,dx_fast]
  funext p
  simp only [fast,Function.comp_apply,TubeLap.D,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,
    smul_eq_mul]
  by_cases hp : p.1 ∈ band h
  · rw [turn_eq hg hh hp,stretch_eq hh hp,window,
      indicator_of_mem (show p ∈ {q : Pt | q.1 ∈ band h} from hp)]
    simp only [Function.comp_apply,point]
    ring
  rw [hr.zero (point h p) hp,hr.x.zero (point h p) hp,hr.y'.zero (point h p) hp,
    hr.x.x.zero (point h p) hp,hr.y'.y'.zero (point h p) hp]
  ring

lemma action (hg : g.Admissible) (v : ∀ n, SmallStep g (l n))
    (hb : ∀ n, Setup g (l n) (T n)) (hr : ∀ n, TubeLap.Profile g (l n) (F n))
    (hj : Jets (fun n => fast (l n) (F n)))
    (hv : ∀ n, Walls g (l n) (W n) c C) (hC : 0 < C) :
    Fall (fun n => fast (l n) (TubeLap.D g (l n) (W n) (F n))) := by
  have he (n : ℕ) := fast_action hg (v n).pos (hr n) (W n)
  simp only [he]
  have ha := (stretch_control hg v 0).2
  have hk := (curvature_control hg v 0).2
  have ht := (turn_control hg v 0).2
  have hh : Bound 0 (fun n _ => l n) :=
    (constants (v:=l) (fun n => (abs_of_pos (v n).pos).trans_le (v n).le) 0).2
  have hp := hj.base.linear (G:=fun n => window g (l n) (W n))
    hC (fun n => window_bound (hb n) (hv n) hC)
  exact ((((hj.tangent.base.mul ht).sub hj.tangent.tangent.base).sub
    ((hj.x.x.base.mul ha).mul ha)).sub (((hj.x.base.mul hk).mul hh).mul ha)).add
      ((hp.mul ha).mul ha)

end Tangential.ModeBounds
