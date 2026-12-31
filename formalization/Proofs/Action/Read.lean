module
public import Proofs.Action.Tangent

/-! Stress and kinetic mass as analytic functions of speed and input. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Switching.Low
open scoped Topology RealInnerProductSpace
variable {c : Cells} {T : ℝ} (b : Frame c T) {x : H T}

def graphCubic (x : H T) := ⟪b.R x,b.prod x x⟫
def massZ (x : H T) := ⟪b.R x,b.angularOp x⟫
def stressRead (q : ℝ × H T) := (b.graphCubic q.2/6 - q.1^2*b.massZ q.2)/T
def actionRead (q : ℝ × H T) := q.1*b.massZ q.2/tau

lemma graphCubic_eq (x : H T) :
    b.graphCubic x = pair (some T) (b.B x) ((b.B x : Field)*(b.B x : Field)) :=
  pair_of_ae (b.R_ae _) (b.prod_ae _ _)

lemma massZ_eq (hx : Core T (b.B x)) :
    b.massZ x = pair (some T) (dy (b.B x)) (dy (b.B x)) := by
  rw [massZ,pair_of_ae (b.R_ae _) (b.angular_ae hx),k_pair b.pos hx hx]

lemma read_physical {r : ℝ} (hr : 0 < r) (hx : b.equationMap r x = 0)
    (hp : PositiveCell c.upper (stretch r (b.B x))) :
    c.stress (stretch r (b.B x)) 0 = b.stressRead (r,x) ∧
    sqMass (slab (T/r)) (dy (stretch r (b.B x))) / tau = b.actionRead (r,x) := by
  have he := mul_div_cancel₀ T hr.ne'
  have hw := b.solution_core hr he hx
  constructor
  · rw [stressRead,b.graphCubic_eq,b.massZ_eq hw,eq_div_iff b.pos.ne',mul_comm]
    exact b.lines.scaled_mean hr he (div_pos b.pos hr) hw hp
  change sqMass (region (some (T/r))) _ / tau = _
  rw [actionRead,b.massZ_eq hw,← pair_self,dy_stretch,pair_smul,pair_smul_right,
    pair_stretch hw.second.l2 hw.second.l2 hr he,mul_inv_cancel_left₀ hr.ne']

lemma graphCubic_analytic (x : H T) : AnalyticAt ℝ b.graphCubic x := by
  let u : H T →L[ℝ] H T →L[ℝ] ℝ := innerSL ℝ
  have hp : AnalyticAt ℝ (fun y => b.prod y y) x :=
    (b.prod.analyticAt_bilinear _).comp (f:=fun y => (y,y)) (analyticAt_id.prod analyticAt_id)
  exact (u.analyticAt_bilinear _).comp (f:=fun y => (b.R y,b.prod y y))
    ((b.R.analyticAt x).prod hp)

lemma massZ_analytic (x : H T) : AnalyticAt ℝ b.massZ x := by
  let u : H T →L[ℝ] H T →L[ℝ] ℝ := innerSL ℝ
  exact (u.analyticAt_bilinear _).comp (f:=fun y => (b.R y,b.angularOp y))
    ((b.R.analyticAt x).prod (b.angularOp.analyticAt x))

lemma stressRead_analytic (q : ℝ × H T) : AnalyticAt ℝ b.stressRead q :=
  (((b.graphCubic_analytic _).comp (analytic_snd q)).div_const.sub
    (((analytic_fst q).pow 2).mul ((b.massZ_analytic _).comp (analytic_snd q)))).div_const

lemma actionRead_analytic (q : ℝ × H T) : AnalyticAt ℝ b.actionRead q :=
  ((analytic_fst q).mul ((b.massZ_analytic _).comp (analytic_snd q))).div_const

end Tangential.Galerkin.Frame
