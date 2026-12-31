module
public import Proofs.TraceTurn.Profile

/-! At the physical endpoint the marked pair and the Gaussian data have the same half-turn count. -/
@[expose] public noncomputable section
namespace Tangential.TraceTurn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeMeasure Reflection Turns

variable {g : Geometry} {c : Cells} {h a η y : ℝ} {ξ : Line}
  {R r u v f : Field} {w : Double} {i : ℕ}


variable (b : Setup g h R) (hf : ContDiffOn ℝ ∞ f g.Ω)
include b

lemma periodic (f : Field) (η : ℝ) : Function.Periodic (g.pData h R f η) g.ell := by
  have hp := TubeWeak.periodic b (TubeLap.base b) f
  have hx := TubeWeak.periodic b (TubeLap.base b).x f
  intro y
  simp only [Geometry.pData,hp y,hp.deriv y,hx y]

include hf

lemma continuous (η : ℝ) : Continuous (g.pData h R f η) := by
  have hp := TubeSource.projected_smooth b (TubeLap.base b) hf
  have hx := TubeSource.projected_smooth b (TubeLap.base b).x hf
  exact hp.continuous.prodMk ((continuous_const.mul (hp.continuous_deriv (by simp))).sub
    (continuous_const.mul hx.continuous))

lemma loop (hm : g.Marked c ξ h R f η) : Loop g.ell (g.pData h R f η) :=
  ⟨continuous b hf η,periodic b f η,fun y => (hm y).2.1⟩

variable (hξ : GaussianCutoff ξ) (hm : g.Marked c ξ h R f 1)
include hξ hm

lemma trace_loop : Loop g.ell (g.dataPair c ξ h f) := by
  refine Loop.data_of (ModeGaussian.gaussian_period b.geo c ξ h (fun y s => tube_period b.geo h y s f))
    ((regular b hξ c hf).of_le (by simp)) ?_
  · intro y
    simpa only [one_smul,sub_self,zero_smul,zero_add] using!
      (hm y).2.2 rfl 1 (right_mem_Icc.mpr zero_le_one)

lemma together :
    turns g.ell (g.pData h R f 1) = turns g.ell (g.dataPair c ξ h f) := by
  have ha := amplitude b hξ c
  have hp := ModeGaussian.gaussian_period b.geo c ξ h b.input.2.2.2.1
  refine triangular (loop b hf hm) ha.continuous
    (continuous_const.mul (ha.continuous_deriv (by simp))) hp
    (g:=fun t => h*deriv (g.rGaussian c ξ h R) t) (fun y => ?_) (fun y => (hm y).1)
    (trace_loop b hf hξ hm) (fun y => ?_)
  · simp only [hp.deriv y]
  exact (hm y).2.2 rfl

theorem trace (he : turns g.ell (g.pData h R f 1) = 2*(i/2)) :
    g.TraceCount c ξ h i f := by
  have h₁ := trace_loop b hf hξ hm
  have h₂ : ContDiff ℝ 1 (g.G c ξ h f) := (regular b hξ c hf).of_le (by simp)
  have h₃ := (Turns.count b.geo.length b.pos (h₂.differentiable one_ne_zero) h₁).1
  erw [← together b hf hξ hm,he] at h₃
  exact ⟨ModeGaussian.gaussian_period b.geo c ξ h (fun y s => tube_period b.geo h y s f),
    h₂,fun y => ⟨h₁.nz y,Turns.simple (h₁.nz y)⟩,h₃⟩

end Tangential.TraceTurn
