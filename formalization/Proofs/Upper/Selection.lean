module
public import Proofs.Upper.Stability

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {h a C : ℝ}

structure Selected (g : Geometry) (A : ℝ → Field) (h a C : ℝ) : Prop
    extends Positive g A h a where
  cpos : 0 < C
  size : g.Size (A h - g.m) (C*h)
  growth : ∀ x ∈ g.closed, a*(1 + |g.q x|/h) ≤ g.Bh A h x ∧
    g.Bh A h x ≤ C*(1 + |g.q x|/h)

lemma select_family (hg : g.Admissible) :
    ∃ (A : ℝ → Field) (a C : ℝ), 0 < a ∧ 0 < C ∧ Small fun h => Selected g A h a C := by
  obtain ⟨A,a,C,ha,hC,r,hr,hb⟩ := Barrier.family hg
  refine ⟨A,a,C,ha,hC,r,hr,fun h hh => ?_⟩
  obtain ⟨hu,hs,hg'⟩ := hb _ hh
  refine ⟨⟨hg,hu,ha,fun x hx => ?_⟩,hC,hs,hg'⟩
  exact le_trans (le_mul_of_one_le_right ha.le
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hu.1.le))) (hg' x hx).1

theorem Selected.properties (b : Selected g A h a C) :
    g.Solution h (A h) ∧ ContDiffOn ℝ ∞ (A h) g.closed ∧
    g.SemiStable h (A h) ∧ g.Size (A h - g.m) (C*h) ∧
    (∀ x ∈ g.closed, a*(1 + |g.q x|/h) ≤ g.Bh A h x ∧
      g.Bh A h x ≤ C*(1 + |g.q x|/h)) ∧
    (∀ u, g.Solution h u → g.Spectrum h u ∧
      (g.SemiStable h u ↔ g.equal u (A h)) ∧
      (g.equal u (A h) ∨ ∀ x ∈ g.closed, 0 < deficit A h u x)) ∧
    (∀ w, g.DeficitSolution A h w ↔ g.Solution h (recover A h w)) :=
  ⟨b.sol,b.sol.smooth b.geo,b.stable,b.size,b.growth,fun _ hu => b.complete hu,
    deficit_iff b.geo b.sol⟩

/-- The solution, order, spectrum, stability and deficit clauses of Upper,
together with the separation clause of Localization, for the same family. -/
theorem selection (hg : g.Admissible) :
    ∃ A : ℝ → Field,
      (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
        g.Solution h (A h) ∧ ContDiffOn ℝ ∞ (A h) g.closed ∧
        g.SemiStable h (A h) ∧ g.Size (A h - g.m) (C*h) ∧
        (∀ x ∈ g.closed, a*(1 + |g.q x|/h) ≤ g.Bh A h x ∧
          g.Bh A h x ≤ C*(1 + |g.q x|/h)) ∧
        (∀ u, g.Solution h u → g.Spectrum h u ∧
          (g.SemiStable h u ↔ g.equal u (A h)) ∧
          (g.equal u (A h) ∨ ∀ x ∈ g.closed, 0 < deficit A h u x)) ∧
        (∀ w, g.DeficitSolution A h w ↔ g.Solution h (recover A h w))) ∧
      (∃ a : ℝ, 0 < a ∧ Small fun h => ∀ u, g.Solution h u → ¬ g.equal u (A h) →
        a ≤ g.supNorm (deficit A h u)) := by
  obtain ⟨A,a,C,ha,hC,r,hr,hb⟩ := select_family hg
  exact ⟨A,⟨a,C,ha,hC,r,hr,fun _ hh => (hb _ hh).properties⟩,
    a,ha,r,hr,fun _ hh _ hu => (hb _ hh).away hu⟩

end Tangential.Wall
