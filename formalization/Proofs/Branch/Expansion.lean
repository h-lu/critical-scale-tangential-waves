module
public import Proofs.Branch.Radius

/-! The order-two approximation in the graph norm, with a uniform
cubic error for positive physical amplitudes. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology
variable {c : Cells} (b : Frame c c.LStar) {p q : Line}

def quadraticPoint (a : ℝ) :=
  b.linePoint + (c.normalizer*a) • b.tone 1 +
    (c.normalizer*a)^2 • b.correct (b.tone 1)

lemma correction_core : Core c.LStar (b.B (b.correct (b.tone 1))) := by
  have hh := b.J_correct
  rw [tone,b.prod_input] at hh
  exact b.jacobi_core (b.lines.bottom _) _ hh

lemma quadratic_core (a : ℝ) : Core tau (b.angles (b.quadraticPoint a)) := by
  have ht : Core tau (b.angles (b.tone 1)) := (b.angles_core _).mpr
    (by rw [b.tone_B]; exact b.lines.harmonic_core 1)
  have hu := (b.angles_core _).mpr b.correction_core
  rw [quadraticPoint,map_add,map_add,b.angles_line,map_smul,map_smul]
  exact (b.base_core.add (ht.smul _)).add (hu.smul _)

lemma quadratic_angles (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) (a : ℝ) :
    b.angles (b.quadraticPoint a) = c.expansion p q a := by
  have ht : c.normalizer • b.angles (b.tone 1) = tensor c.φ Real.cos := by
    rw [angles_eq,b.tone_B,b.lines.first_stretch]
  rw [quadraticPoint,map_add,map_add,b.angles_line,map_smul,map_smul,
    mul_comm c.normalizer a,mul_smul,ht,mul_pow,b.lines.normalizer_sq,angles_eq,
    b.correct_value hp hq]
  ext x
  simp only [Cells.expansion,Pi.add_apply,Pi.smul_apply,smul_eq_mul,liftLine,tensor,
    stretch_apply,overtone,overtone.cos_two b.lines,mul_inv_cancel_left₀ b.lines.kStar_pos.ne',
    show ∀ z, Angle.c c.LStar 0 z = 1 by simp [Angle.c,Angle.freq]]
  have := b.pos
  field_simp

variable {b} {g : ℝ → H c.LStar} (hg : b.Branch g)
include hg

lemma Branch.chart_remainder : ∃ r : ℝ → H c.LStar, AnalyticAt ℝ r 0 ∧
    ∀ᶠ a in 𝓝 (0:ℝ), b.signedPoint g a - b.quadraticPoint a =
      (c.normalizer*a)^2 • (a • r a) := by
  have hu : AnalyticAt ℝ (fun a => g (c.normalizer*a)) 0 :=
    (show AnalyticAt ℝ g (c.normalizer*0) by simpa using hg.analytic).comp
      (f:=fun a => c.normalizer*a) (analyticAt_const.mul analyticAt_id)
  obtain ⟨r,hr,he⟩ := analytic_first ((b.correct_analytic _).comp hu)
  refine ⟨r,hr,?_⟩
  filter_upwards [he,(normalized_limit c).eventually hg.root] with a ha hx
  simp only [Function.comp_apply,mul_zero,hg.value] at ha
  rw [signedPoint,wavePoint,(b.chart_iff _ _).mp hx,ha,smul_add,smul_smul,← sq,
    smul_add,quadraticPoint]
  abel

theorem Branch.graph_remainder (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (0:ℝ), 0 ≤ a → Core tau (b.profile g a) →
      graphNorm (graphJet (b.profile g a - c.expansion p q a)) ≤ C*a^3 := by
  obtain ⟨r,hr,he⟩ := hg.chart_remainder
  obtain ⟨C,hC,h⟩ := b.upper_angles
  have hn := b.lines.normalizer_pos
  refine ⟨C*c.normalizer^2*(‖r 0‖+1),by positivity,?_⟩
  filter_upwards [he,hr.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖r 0‖))]
    with a ha hu hpos hc
  have hs := b.quadratic_core a
  have hh : Core tau (b.angles (b.signedPoint g a - b.quadraticPoint a)) := by
    rw [map_sub]; exact hc.sub hs
  rw [profile,← b.quadratic_angles hp hq,← map_sub]
  apply (h _ hh).trans
  rw [ha,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hpos]
  calc
    _ ≤ C * ((c.normalizer*a)^2 * (a * (‖r 0‖+1))) := by gcongr
    _ = _ := by ring

end Tangential.Galerkin.Frame
