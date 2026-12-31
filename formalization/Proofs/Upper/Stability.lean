module
public import Proofs.Upper.Test

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {h a : ℝ} {u : Field} {A : ℝ → Field}

theorem negative_cubic (hg : g.Admissible) (ha : g.Solution h (A h))
    (hu : g.Solution h u) :
    g.Q h u (jet (deficit A h u)) = -(∫ x in g.Ω, deficit A h u x ^ 3) := by
  obtain ⟨hw,he⟩ := load_eq hg ha hu
  have hc := (deficit_solution hg ha hu).2.1.1.continuousOn
  have hv := (hu.potential_smooth hg).continuousOn
  have hf : ContinuousOn (deficit_load g h u (deficit A h u)) g.closed :=
    (((hc.pow 2).neg.sub (hv.mul hc)).div_const _)
  rw [Q,(domain hg).form_test hw he hc hf hv,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [deficit_load,mul_div_cancel₀ _ (sq_pos_of_pos hu.1).ne']
  ring

namespace Positive
variable (s : Positive g A h a)
include s

theorem unstable (hu : g.Solution h u) (hne : ¬g.equal u (A h)) :
    g.Q h u (jet (deficit A h u)) < 0 := by
  rw [negative_cubic s.geo s.sol hu,neg_lt_zero]
  apply s.dom.integral_positive s.geo.connected.nonempty ((s.deficit_cont hu).pow 3)
  exact fun x hx => pow_pos ((s.strict hu).resolve_left hne _ (subset_closure hx)) _

theorem stable_iff (hu : g.Solution h u) : g.SemiStable h u ↔ g.equal u (A h) := by
  refine ⟨fun hst => ?_,s.stable_of_eq⟩
  by_contra hne
  exact (s.unstable hu hne).not_ge (hst _ (load_eq s.geo s.sol hu).1)

theorem complete (hu : g.Solution h u) :
    g.Spectrum h u ∧ (g.SemiStable h u ↔ g.equal u (A h)) ∧
      (g.equal u (A h) ∨ ∀ x ∈ g.closed, 0 < deficit A h u x) :=
  ⟨hu.spectrum s.geo,s.stable_iff hu,s.strict hu⟩

end Positive

end Tangential.Wall
