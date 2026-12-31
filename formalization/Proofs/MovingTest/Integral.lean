module
public import Proofs.MovingTest.Band

/-! Differentiation of moving sections and the normal Green identity. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g V : Field} {c : Cells} {z : ℝ}

lemma Same.integral (h : Same f g z) : sectionInt f =ᶠ[𝓝 z] sectionInt g := by
  filter_upwards [h] with t ht
  simp only [sectionInt,ht]

def op (V f : Field) : Field := V * f - lap f

namespace Good

lemma diff (h : Good f) : Differentiable ℝ f := h.smooth.differentiable (by simp)

lemma int (h : Good f) (z : ℝ) : Integrable (fun s => f (s,z)) := by
  obtain ⟨g,hg,he⟩ := h z
  simpa only [he.self_of_nhds] using! hg.decay.slice z

lemma integral_smooth (h : Good f) : ContDiff ℝ ∞ (sectionInt f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨g,hg,he⟩ := h z
  exact hg.integral_smooth.contDiffAt.congr_of_eventuallyEq he.integral

lemma integrated (h : Good f) : deriv (sectionInt f) = sectionInt (dy f) := by
  ext z
  obtain ⟨g,hg,he⟩ := h z
  rw [he.integral.deriv_eq,hg.integrated,he.y.integral.eq_of_nhds]

lemma integral_dx (h : Good f) (z : ℝ) : sectionInt (dx f) z = 0 := by
  obtain ⟨g,hg,he⟩ := h z
  rw [he.x.integral.eq_of_nhds]
  exact hg.decay.integral_dx hg.x.decay (hg.smooth.differentiable (by simp)) z

lemma operator (h : Good f) (hV : Moderate V) : Good (op V f) :=
  (h.mul_left hV).sub (h.x.x.add h.y.y)

lemma projected (h : Good f) (k : Good g) : ContDiff ℝ ∞ (proj f g) :=
  (k.mul h).integral_smooth

lemma projected_deriv (h : Good f) (k : Good g) :
    deriv (proj f g) = proj f (dy g) + proj (dy f) g := by
  change deriv (sectionInt (g*f)) = _
  rw [(k.mul h).integrated,dy_mul k.diff h.diff]
  ext z
  exact integral_add ((k.y.mul h).int z) ((k.mul h.y).int z)

lemma green (h : Good f) (k : Good g) (z : ℝ) :
    proj f (dx g) z = -proj (dx f) g z := by
  have hh := (k.mul h).integral_dx z
  rw [dx_mul k.diff h.diff] at hh
  exact eq_neg_of_add_eq_zero_left ((integral_add ((k.x.mul h).int z) ((k.mul h.x).int z)).symm.trans hh)

end Good

lemma potential_moderate (hc : c.Lines) (hw : PositiveCell c.upper f) :
    Moderate (potential c f) := by
  rw [show potential c f = meanPotential c (c.normalized f) (c.normalized f) by
    ext x; simp only [potential,meanPotential,liftLine,Pi.sub_apply]; ring]
  exact hc.mean_growth (hc.normalized hw) (hc.normalized hw)

end Tangential.MovingTest

