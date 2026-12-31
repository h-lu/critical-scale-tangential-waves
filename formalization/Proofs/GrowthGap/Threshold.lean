module
public import Proofs.GrowthGap.Fiber

/-! A pointwise amplitude threshold suffices for the strong normal inequality, uniformly in the phase. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {b d : ℝ}

lemma threshold (hc : c.Lines) (hs : Separated c c.upper c.φplus (c.μ^2) b)
    (hd : d < b) :
    ∃ ρ > 0, ∀ X A, PositiveCell c.upper X → EvenZ X → UnitFrame X A →
      ∀ a z, X (0,c.unitScale*z+a) ≤ ρ →
        Remote c (shift X a) (rescaled c (shift A a)) d z := by
  obtain ⟨ε,hε,he⟩ := margin hd
  obtain ⟨δ,hδ,hh⟩ := TailAxis.uniform hc hε
  let M := |∫ s, c.φplus s|+1
  have hp : 0 < M := by unfold M; positivity
  refine ⟨min ε (δ/M),lt_min hε (div_pos hδ hp),fun X A hX hE hA a z h => ?_⟩
  let y := c.unitScale*z+a
  have hr : P c X y ≤ δ := by
    refine (TailAxis.peak_proj hc hX y).trans ?_
    have ht : (∫ s, c.φplus s) ≤ M := (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)
    exact (mul_le_mul_of_nonneg_left ht (hX.2.2 _).le).trans
      ((le_div_iff₀ hp).mp (h.trans (min_le_right ..)))
  obtain ⟨h1,h2⟩ := hh _ _ hX hE hA y hr
  have hv : 1 ≤ c.v₀ := hc.v₀_gt.le
  have hw := hX.shift a
  have ha := (hA.shift (hX.smooth hc.isUpper) a).toFrame
  have hg : Good (rescaled c (shift A a)) := of_atlas
    ((frame_rescaled hc (hw.smooth hc.isUpper) ha).atlas
      (SmoothRapid.y ((hc.normalized hw).higher hc)))
  refine fiber_gap hc hs hg he (fun s => ?_) ?_ ?_
  · rw [Cells.normalize_eq,Pi.smul_apply,smul_eq_mul,dilate,shift]
    exact (mul_le_of_le_one_left (hX.2.2 _).le (inv_le_one_of_one_le₀ hv)).trans
      ((hX.le_axis hc.isUpper _ _).trans (h.trans (min_le_left ..)))
  · rw [dist_axis hc]; exact h1.le
  rw [motion hc (hA.smooth.differentiable (by simp))]
  exact (mul_le_of_le_one_left (size_nonneg _ _)
    (inv_le_one_of_one_le₀ (one_le_sqrt.mpr hv))).trans h2.le

end Tangential.GrowthGap

