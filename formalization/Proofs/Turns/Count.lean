module
public import Proofs.Turns.Cross

/-! A bijection with the half-open integer interval accounts for a crossing at the chosen origin. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


def zeros (L : ℝ) (f : Line) := {t ∈ Ico 0 L | f t = 0}

structure Counts (f g : Line) : Prop where
  cont : Continuous g
  levels : ∀ t, f t = 0 ↔ ∃ k : ℤ, g t = k
  up : ∀ k : ℤ, Cross g k

namespace Counts
variable (e : Counts f g)
include e

lemma lift {t : ℝ} (ht : f t = 0) : g t = (⌈g t⌉ : ℤ) := by
  obtain ⟨k,hk⟩ := (e.levels t).mp ht
  rw [hk,Int.ceil_intCast]

lemma bijective (hL : 0 < L) : BijOn (fun t => ⌈g t⌉) (zeros L f) (Ico ⌈g 0⌉ ⌈g L⌉) := by
  refine ⟨fun t ht => ?_,?_,?_⟩
  · have hh := e.lift ht.2
    refine ⟨Int.ceil_le.mpr ?_,Int.lt_ceil.mpr ((e.up _).rise e.cont ht.1.2 hh.ge)⟩
    by_contra! h
    exact ((e.up _).stays e.cont ht.1.1 h).ne hh.symm
  · intro x hx y hy hxy
    dsimp only at hxy
    exact (e.up _).unique e.cont (e.lift hx.2) ((e.lift hy.2).trans (by rw [hxy]))
  · intro k hk
    have ha := Int.ceil_le.mp hk.1
    have hb := Int.lt_ceil.mp hk.2
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hL.le e.cont.continuousOn (show
      (k:ℝ) ∈ Icc (g 0) (g L) from ⟨ha,hb.le⟩)
    refine ⟨t,⟨⟨ht.1,ht.2.lt_of_ne ?_⟩,(e.levels t).mpr ⟨k,he⟩⟩,?_⟩
    · rintro rfl
      exact hb.ne he.symm
    simp only [he,Int.ceil_intCast]

lemma count (hL : 0 < L) (he : g L = g 0 + k) :
    Exactly (zeros L f) k.toNat := by
  have hh := e.bijective hL
  refine ⟨hh.finite_iff_finite.mpr (finite_Ico ..),hh.ncard_eq.trans ?_⟩
  rw [← Finset.coe_Ico,ncard_coe_finset,Int.card_Ico,he,Int.ceil_add_intCast,add_sub_cancel_left]

end Counts

end Tangential.Turns
