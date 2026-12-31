module
public import Proofs.CylStart.Straight

/-! The exact index at the start of the deformation, in one-based min–max order. -/
@[expose] public noncomputable section
namespace Tangential.CylStart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear WholeGap

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V U W f u : Field} {T L : ℝ} {v : Jet}


lemma index (S : CylForm.System c T M V) (hs : Start T M V n) (hn : 1 ≤ n) :
    level (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V) (2*n) = 0 := by
  obtain ⟨r⟩ := S.resolution
  obtain ⟨⟨h₁,h₂⟩,v,hv⟩ := hs
  let m := 2*n-1
  have he : m+1 = 2*n := by unfold m; omega
  have hl : 0 ≤ r.l m := le_of_not_gt (mt (r.below_iff m).mpr h₂)
  have hu : ∃ i, r.l i = 0 := by
    by_contra! hh
    exact r.vanish hv fun i hi => (hh i hi).elim
  obtain ⟨i,hi⟩ := hu
  have hm : m ≤ i := by
    by_contra! ht
    have hp : 2*n-1 = m-1+1 := by omega
    rw [hp] at h₁
    have ha := (r.below_iff _).mp h₁
    exact (lt_irrefl (0:ℝ)) (hi.symm.trans_lt ((r.mono (by omega)).trans_lt ha))
  rw [← he,r.level]
  exact le_antisymm ((r.mono hm).trans_eq hi) hl

theorem zero (d : Built g c A I₀) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 0 I n →
    0 < I → ∀ δ, levels d h 0 I δ (2*n) = 0 := by
  obtain ⟨_,_,hh⟩ := systems d
  filter_upwards [hh,initial d] with h hs hz I n z hi δ
  obtain ⟨S,_⟩ := hs 0 I n z δ
  exact index S (hz I n z hi δ) z.wind

end Tangential.CylStart
