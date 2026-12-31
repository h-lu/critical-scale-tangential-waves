module
public import Proofs.PhaseShift.Taylor
public import Proofs.GrowingAxis.Stretch

/-! First variation of the physical source in normal coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseShift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseUpper Wall.Expansion TubeMeasure

variable {g : Geometry} {c : Cells} {F A T : ℝ → Field} {P : Line}
  {I t y s δ a C : ℝ} {u v : Field} {f : Line} {x : Pt}

def crossing (g : Geometry) (x : Pt) :=
  g.κ x.1 * dy (dy (g.pull g.q)) (x.1,0) * x.2^3

lemma chart_limit (g : Geometry) (x : Pt) :
    Tendsto (fun t => chart g t x) (𝓝[>] (0:ℝ)) (𝓝 (g.γ x.1)) := by
  have h : Continuous (fun t => chart g t x) := by unfold chart Geometry.tube; fun_prop
  simpa [chart,Geometry.tube] using (h.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

lemma signed_deriv (hg : g.Admissible) (y : ℝ) : dy (g.pull g.q) (y,0) = g.κ y := by
  have hd : HasDerivAt (g.tube y) (g.normal y) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (g.normal y)).const_add
      (g.γ y)
  have hq : DifferentiableAt ℝ g.q (g.tube y 0) := by
    simpa [Geometry.tube] using (hg.frame.q_at (hg.mem y)).differentiableAt (by simp)
  have hh := hq.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [show g.tube y 0 = g.γ y by simp [Geometry.tube],hg.frame.normal_deriv] at hh
  exact hh.deriv

lemma source (hg : g.Admissible) (x : Pt) :
    Tendsto (fun t => ((g.q (chart g t x)/t)^2 - (g.κ x.1*x.2)^2)/t) (𝓝[>] (0:ℝ))
      (𝓝 (crossing g x)) := by
  obtain ⟨b⟩ := Wall.Jet.chart_exists hg
  let f := fun r => b.q (g.tube x.1 r)
  have hr : ContDiff ℝ ∞ f := b.q_reg.comp (f:=g.tube x.1)
    (by unfold Geometry.tube; fun_prop)
  have he : f =ᶠ[𝓝 0] fun r => g.q (g.tube x.1 r) := by
    have h : Continuous (g.tube x.1) := by unfold Geometry.tube; fun_prop
    exact (b.identity g.q (b.at_curve x.1)).comp_tendsto
      (show Tendsto (g.tube x.1) (𝓝 0) (𝓝 (g.γ x.1)) by
        simpa [Geometry.tube] using h.tendsto 0)
  have hf : deriv f 0 = g.κ x.1 := he.deriv_eq.trans (signed_deriv hg _)
  have hd : deriv (deriv f) 0 = dy (dy (g.pull g.q)) (x.1,0) := he.deriv.deriv_eq
  have hz : GrowingAxis.stretch x.2 f 0 = 0 := by
    rw [GrowingAxis.stretch,mul_zero,he.eq_of_nhds]
    simp [Geometry.tube,hg.vanishes]
  have hu : ContDiff ℝ ∞ (GrowingAxis.stretch x.2 f) :=
    hr.comp (f:=fun t => x.2*t) (by fun_prop)
  have hh := squared hu hz
  rw [GrowingAxis.scale_second (hr.of_le (by simp))] at hh
  simp only [GrowingAxis.scale_deriv
    (hr.differentiable (by simp)),mul_zero,hf,hd] at hh
  have ha : g.κ x.1 * x.2 * (dy (dy (g.pull g.q)) (x.1,0) * x.2^2) =
      crossing g x := by unfold crossing; ring
  rw [ha] at hh
  refine hh.congr' ?_
  filter_upwards [(chart_limit g x).eventually (b.opened.mem_nhds (b.at_curve x.1))] with t ht
  rw [← b.q_eq ht]
  simp only [GrowingAxis.stretch,f,mul_comm x.2 t,chart]

end Tangential.PhaseShift
