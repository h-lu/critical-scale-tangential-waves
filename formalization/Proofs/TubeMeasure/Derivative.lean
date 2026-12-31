module
public import Proofs.TubeMeasure.Frame

/-! The tube differential in physical arclength and the scaled signed normal coordinate. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

variable {g : Geometry} {h : ℝ}

def chart (g : Geometry) (h : ℝ) (p : Pt) := g.tube p.1 (h*p.2)
def factor (g : Geometry) (h : ℝ) (p : Pt) := 1+g.curvature p.1*h*p.2

def matrix (g : Geometry) (h : ℝ) (p : Pt) : Pt →L[ℝ] Pt :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (factor g h p • deriv g.γ p.1) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (h • g.normal p.1)

lemma apply_matrix (p v : Pt) : matrix g h p v =
    v.1 • factor g h p • deriv g.γ p.1 + v.2 • h • g.normal p.1 := rfl

lemma chart_smooth (hg : g.Admissible) (h : ℝ) : ContDiff ℝ ∞ (chart g h) :=
  hg.frame.tube_smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

lemma factor_smooth (hg : g.Admissible) (h : ℝ) : ContDiff ℝ ∞ (factor g h) :=
  contDiff_const.add ((((SectionCut.curvature_reg hg).smooth.comp contDiff_fst).mul
    contDiff_const).mul contDiff_snd)

lemma chart_deriv (hg : g.Admissible) (h : ℝ) (p : Pt) :
    HasFDerivAt (chart g h) (matrix g h p) p := by
  have hx := hasFDerivAt_fst (𝕜:=ℝ) (p:=p)
  have hy := hasFDerivAt_snd (𝕜:=ℝ) (p:=p)
  have hd := ((hg.smooth.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hx).add
    ((hy.const_mul h).smul
      ((hg.frame.normal_smooth.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hx))
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [apply_matrix,factor,normal_slope hg,smul_smul]
  module

lemma chart_period (hg : g.Admissible) (h y s : ℝ) :
    chart g h (y+g.ell,s) = chart g h (y,s) := hg.frame.tube_period _ _

lemma factor_period (hg : g.Admissible) (h y s : ℝ) :
    factor g h (y+g.ell,s) = factor g h (y,s) := by
  simp only [factor,hg.frame.curvature_period y]

end Tangential.TubeMeasure
