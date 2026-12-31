module
public import Proofs.ReflectLevel.Limits

/-! The fixed-step part of the original physical level condition for every admissible section. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h : ℝ} {u R : Field}

theorem fixed (hg : g.Admissible) (hu : g.Solution h u) (hr : g.UnitSection h R) :
    ∀ i : ℕ, 1 ≤ i →
      g.reflectedLevel h u R 1 i = g.eigenvalue h u i ∧
      ContinuousOn (fun η => g.reflectedLevel h u R η i) (Icc 0 1) := by
  obtain ⟨S⟩ := system_of_smooth hg hu.1 (hu.potential_smooth hg)
  obtain ⟨r⟩ := S.resolution
  let b : Family g h u R := ⟨⟨⟨hg,hu.1⟩,hr⟩,S,r⟩
  rintro (_ | n) hi
  · exact (Nat.not_succ_le_zero 0 hi).elim
  exact ⟨b.endpoint n,b.continuous n⟩

theorem eventually_fixed {c : Cells} {A : ℝ → Field} {B : ℝ} {H : Steps} {U F : Solutions}
    (hg : g.Admissible) (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U F) :
    ∀ᶠ n in atTop, ∀ i : ℕ, 1 ≤ i →
      g.reflectedLevel (H n) (U n) (F n) 1 i = g.eigenvalue (H n) (U n) i ∧
      ContinuousOn (fun η => g.reflectedLevel (H n) (U n) (F n) η i) (Icc 0 1) := by
  filter_upwards [hs.2,hr.1] with n hn hm
  exact fixed hg hn.1 hm

end Tangential.ReflectLevel
