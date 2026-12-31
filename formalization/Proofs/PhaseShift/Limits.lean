module
public import Proofs.PhaseShift.Equation

/-! Limits of the geometric terms and the first two normal derivatives of the upper expansion. -/
@[expose] public noncomputable section
namespace Tangential.PhaseShift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseUpper Wall.Expansion TubeMeasure

variable {g : Geometry} {c : Cells} {F A T : ℝ → Field} {P : Line}
  {I t y s δ a C : ℝ} {u v : Field} {f : Line} {x : Pt}

lemma lap_limit (hg : g.Admissible) (x : Pt) :
    Tendsto (fun t => lap g.p (chart g t x)) (𝓝[>] (0:ℝ)) (𝓝 (lap g.p (g.γ x.1))) := by
  obtain ⟨b⟩ := Wall.Jet.chart_exists hg
  have he := b.p_reg.continuous.continuousAt.tendsto.comp (chart_limit g x)
  have hh (z) (hz : z ∈ b.O) : lap b.p z = lap g.p z :=
    Wall.local_lap (b.identity _ hz)
  rw [hh _ (b.at_curve _)] at he
  refine he.congr' ?_
  filter_upwards [(chart_limit g x).eventually (b.opened.mem_nhds (b.at_curve x.1))]
    with t ht using hh _ ht

lemma drift_limit (hg : g.Admissible) (x : Pt) :
    Tendsto (fun t => TubeLap.drift g t x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hd (t) : dx (factor g t) x = deriv g.curvature x.1 * (t*x.2) := by
    have hh := ((SectionCut.curvature_reg hg).smooth.differentiable (by simp) x.1).hasDerivAt
    exact (((hh.mul_const t).mul_const x.2).const_add 1).deriv.trans (mul_assoc ..)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hf : Tendsto (fun t => factor g t x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [factor] using (ht.const_mul (g.curvature x.1) |>.mul_const x.2 |>.const_add 1)
  simp only [TubeLap.drift,hd]
  simpa using! ((ht.mul_const x.2).const_mul (deriv g.curvature x.1)).div hf one_ne_zero

lemma right_limit (hg : g.Admissible) (h : Trace g c A T δ) (x : Pt) :
    Tendsto (right g T x) (𝓝[>] (0:ℝ))
      (𝓝 (g.curvature x.1 * dy (term T 0) x + lap g.p (g.γ x.1))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hf : Tendsto (fun t => factor g t x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [factor] using (ht.const_mul (g.curvature x.1) |>.mul_const x.2 |>.const_add 1)
  have hh := h.series.next h.radius (h.series.first h.radius)
  have hx := h.series.x.next h.radius hh.2.1
  have hz := (hx.2.1 x).sub ((drift_limit hg x).mul (hh.2.1 x))
  have hr := ((hh.2.2 x).const_mul (g.curvature x.1)).div hf one_ne_zero
  simpa only [zero_mul,div_one,zero_div,add_zero] using!
    (hr.add (lap_limit hg x)).add ((ht.mul hz).div (hf.pow 2) (by norm_num))

lemma second_limit (h : Trace g c A T δ) (x : Pt) :
    Tendsto (fun t => (dy (dy (T t)) x - dy (dy (term T 0)) x)/t) (𝓝[>] (0:ℝ))
      (𝓝 (dy (dy (term T 1)) x)) := by
  have hr := h.series.rest h.radius 1
  have hh := hr.next h.radius (hr.first h.radius)
  have he := (hr.y.next h.radius hh.2.2).2.2 x
  refine he.congr fun t => ?_
  have h₁ := (h.series.reg t).differentiable (by simp)
  have h₂ := (h.source 0).smooth.differentiable (by simp)
  change dy (dy (t⁻¹ • (T t - term T 0))) x = _
  rw [dy_smul,dy_smul,dy_sub h₁ h₂,dy_sub (diff_dy ((h.series.reg t).of_le (by simp)))
    (diff_dy ((h.source 0).smooth.of_le (by simp))),Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    div_eq_inv_mul]

end Tangential.PhaseShift
