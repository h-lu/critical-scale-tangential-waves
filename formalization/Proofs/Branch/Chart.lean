module
public import Proofs.Branch.Parity

/-! Divide by the first Fourier amplitude formally before solving.
The resulting equation is polynomial and regular even at amplitude zero. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Switching.Low
open scoped Topology
variable {c : Cells} (b : Frame c c.LStar)

def tune (x : H c.LStar) := b.modeFunc 1 (b.prod x x) / c.a
def forcing (x : H c.LStar) := b.prod x x - b.tune x • b.angularOp x
def correct (x : H c.LStar) := b.response (b.forcing x)
def chartEq (p : ℝ × H c.LStar) := p.2 - b.tone 1 - p.1 • b.correct p.2

lemma tune_analytic (x : H c.LStar) : AnalyticAt ℝ b.tune x :=
  ((b.modeFunc 1).analyticAt _ |>.comp (f:=fun x => b.prod x x)
    ((b.prod.analyticAt_bilinear _).comp (f:=fun x => (x,x)) (analyticAt_id.prod analyticAt_id))).div_const

lemma correct_analytic (x : H c.LStar) : AnalyticAt ℝ b.correct x := by
  have hp : AnalyticAt ℝ (fun y => b.prod y y) x :=
    (b.prod.analyticAt_bilinear _).comp (f:=fun y => (y,y)) (analyticAt_id.prod analyticAt_id)
  exact (b.response.analyticAt _).comp (f:=b.forcing)
    (hp.sub ((b.tune_analytic x).smul (b.angularOp.analyticAt _)))

lemma chart_analytic (p : ℝ × H c.LStar) : AnalyticAt ℝ b.chartEq p :=
  ((analytic_snd p).sub analyticAt_const).sub
    ((analytic_fst p).smul ((b.correct_analytic _).comp (analytic_snd p)))

abbrev Branch (g : ℝ → H c.LStar) := LocalRoot b.chartEq 0 (b.tone 1) g

theorem branch_exists : ∃ g, b.Branch g := by
  refine implicit_chart (D:=1) (b.chart_analytic _) (by simp [chartEq]) ?_ isUnit_one
  simp only [chartEq,zero_smul,sub_zero]
  exact (hasFDerivAt_id _).sub_const _

lemma chart_iff (a : ℝ) (x : H c.LStar) :
    b.chartEq (a,x) = 0 ↔ x = b.tone 1 + a • b.correct x := by
  rw [chartEq,sub_eq_zero,sub_eq_iff_eq_add']

lemma chart_phase {a : ℝ} {x : H c.LStar} (h : b.chartEq (a,x) = 0) {j : ℤ}
    (hj : j = 1 ∨ j = -1) : b.phaseCoeff j x = if j = 1 then 1 else 0 := by
  nth_rw 1 [(b.chart_iff _ _).mp h]
  rw [map_add,map_smul,correct,b.phase_response hj,smul_zero,add_zero,b.phaseCoeff_tone]

lemma chart_turn {a : ℝ} {x : H c.LStar} (h : b.chartEq (a,x) = 0)
    {u : Turn} {s t : ℝ} (hu : b.Parity u s t) :
    b.chartEq (s*a,s • b.act u x) = 0 ∧ b.tune (s • b.act u x) = s*b.tune x := by
  have he : b.prod (s • b.act u x) (s • b.act u x) = b.act u (b.prod x x) := by
    rw [map_smul,map_smul,smul_apply,smul_smul,← sq,hu.first,one_smul,b.act_prod]
  have ht : b.tune (s • b.act u x) = s*b.tune x := by
    rw [tune,tune,he,b.mode_act hu.cos hu.first,mul_div_assoc]
  have hf : b.correct (s • b.act u x) = b.act u (b.correct x) := by
    rw [correct,correct,forcing,forcing,he,ht,map_smul,smul_smul,
      show s*b.tune x*s = b.tune x by rw [mul_comm s,mul_assoc,← sq,hu.first,mul_one],
      b.act_angular,← b.act_response hu,map_sub (b.act u),map_smul (b.act u)]
  refine ⟨(b.chart_iff _ _).mpr ?_,ht⟩
  rw [hf]
  nth_rw 1 [(b.chart_iff _ _).mp h]
  rw [map_add,map_smul,hu.cos,smul_add,smul_smul,← sq,hu.first,one_smul,smul_smul]

end Tangential.Galerkin.Frame

