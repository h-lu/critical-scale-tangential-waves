module
public import Proofs.ModeTurns.Multiplicity

/-! The Gaussian trace and multiplicity at a level are reduced to its scalar endpoint count. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


def Correct (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) (u : Field) (i : ℕ) :=
  (∀ v, g.Mode h u (g.eigenvalue h u i) v → g.TraceCount c ξ h i v) ∧
    ¬ Directions ℝ (g.Mode h u (g.eigenvalue h u i)) 3

theorem criterion (d : Family g h u R) (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (hm : ∀ η ∈ interval, Marking g c ξ h u R η (path g h u R n η))
    (s : Sample d 0 (path g h u R n 0)) (hs : s.val = 2*((n+1)/2)) :
    Correct g c ξ h u (n+1) := by
  have he : (1:ℝ) ∈ interval := ⟨zero_le_one,le_rfl⟩
  have hk := hm 1 he
  obtain ⟨t,_⟩ := choose_mode d hu he n
  have ht := (transport hu hξ (d.continuous n) hm s t).symm.trans hs
  unfold Correct
  rw [← d.endpoint n]
  exact ⟨fun _ h => physical_trace hu hξ hk t ht h,multiplicity d.tube d.S hu hξ hk⟩

end Tangential.ModeTurns
