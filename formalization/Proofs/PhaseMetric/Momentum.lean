module
public import Proofs.PhaseMetric.Metric

/-! Replacing the auxiliary momentum by the quotient that occurs in the frozen statement. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMetric
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

variable (d : Built g c A I)

lemma transported (n : ℕ) : Close I (n+1) (PhaseWindow.move d.K d.W) (PhaseWindow.move (approxK d n) (approxW d n)) :=
  (compareW d n).move d.geo (actualK d) (compareK d n)

lemma defect (n : ℕ) :
    Rapid (strip I) (n+1) (d.approx.metric g * approxV d n - PhaseWindow.move d.K d.W) := by
  have hh := ((error d (n+1)).times (rapidV d n)).add (small_gap d n)
  rw [show d.approx.metric g * approxV d n - PhaseWindow.move d.K d.W =
      (d.approx.metric g - formalA g)*approxV d n +
      (formalA g*approxV d n - PhaseWindow.move (approxK d n) (approxW d n)) -
      (PhaseWindow.move d.K d.W - PhaseWindow.move (approxK d n) (approxW d n)) by ring]
  exact hh.sub (transported d n).error

theorem momentum (n : ℕ) :
    Close I (n+1) (d.approx.momentum g) (approxV d n) := by
  refine Close.of_right (rapidV d n) ?_
  have hh := (inverse d).times (defect d n)
  rw [zero_add] at hh
  have h₀ : Rapid (strip I) (n+1) 0 := Jets.zero
  refine (h₀.sub hh).congr ?_
  filter_upwards [(bound d).reg,lower d] with t ht hl x hx
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hl _ hx)
  filter_upwards [(ht _ hx).continuousAt.eventually (lt_mem_nhds hp)] with z hz
  change 0 - (d.approx.metric g t z)⁻¹ *
      (d.approx.metric g t z * approxV d n t z - PhaseWindow.move d.K d.W t z) =
    PhaseWindow.move d.K d.W t z / d.approx.metric g t z - approxV d n t z
  field_simp
  ring

lemma actual_momentum : Rapid (strip I) 0 (d.approx.momentum g) :=
  (momentum d 0).left

end Tangential.PhaseMetric
