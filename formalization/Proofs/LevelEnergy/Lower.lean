module
public import Proofs.LevelEnergy.Exclude

/-! Uniform lower control of every reflected level, including varying indices. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

open LevelSplit ReflectLevel

variable {c : Cells} {g : Geometry} {A : ℝ → Field} {B : ℝ} {H : Steps} {U R₀ : Solutions}

lemma families (hg : g.Admissible) (hs : g.SequenceBound A B H U)
    (hr : g.Sections c A H U R₀) :
    ∀ᶠ n in atTop, Nonempty (Family g (H n) (U n) (R₀ n)) := by
  filter_upwards [hs.2,hr.1] with n hn hR
  obtain ⟨S⟩ := Wall.system_of_smooth hg hn.1.1 (hn.1.potential_smooth hg)
  obtain ⟨r⟩ := S.resolution
  exact ⟨⟨⟨⟨hg,hn.1.1⟩,hR⟩,S,r⟩⟩

theorem all_levels (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀) :
    ∀ᶠ n in atTop, ∀ i : ℕ, 1 ≤ i → ∀ η ∈ Icc (0:ℝ) 1,
      min (g.eigenvalue (H n) (U n) i) 0 ≤ g.reflectedLevel (H n) (U n) (R₀ n) η i := by
  filter_upwards [families hg hs hr,anti_nonneg hc hg hu hB hs hr] with n hn hp
  obtain ⟨b⟩ := hn
  rintro (_|i) hi η hη
  · exact (Nat.not_succ_le_zero 0 hi).elim
  exact LevelSplit.lower b hp hη

theorem varying (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀)
    (i : ℕ → ℕ) (hi : ∀ n, 1 ≤ i n)
    (ht : Tendsto (fun n => g.reflectedLevel (H n) (U n) (R₀ n) 1 (i n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ η ∈ Icc (0:ℝ) 1,
      -ε < g.reflectedLevel (H n) (U n) (R₀ n) η (i n) := by
  filter_upwards [all_levels hc hg hu hB hs hr,eventually_fixed hg hs hr,
    ht.eventually (lt_mem_nhds (neg_neg_of_pos hε))] with n hn he hl η hη
  rw [(he (i n) (hi n)).1] at hl
  exact (lt_min hl (neg_neg_of_pos hε)).trans_le (hn (i n) (hi n) η hη)

end Tangential.LevelEnergy
