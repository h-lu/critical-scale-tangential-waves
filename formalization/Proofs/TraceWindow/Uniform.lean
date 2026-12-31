module
public import Proofs.ScalarCut.Count
public import Proofs.PhysicalFull

/-! A fixed spectral window for the exact Gaussian trace count and multiplicity. -/
@[expose] public noncomputable section
namespace Tangential.TraceWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ : ℝ} {ξ : Line}
  {H E : Steps} {U : Solutions} {i : ℕ → ℕ} {u f : Field}


lemma shrink {f : Steps} (hh : ∀ n, 0 < f n)
    (hb : ∀ n : ℕ, f n ≤ 1/((n:ℝ)+1)) : Tendsto f atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (hh i).le) hb
    tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hh⟩

lemma uniform {P : ℝ → Field → ℕ → Prop}
    (hu : ∀ H U, g.SequenceBound A B H U →
      ∀ i : ℕ → ℕ, Tendsto (fun n => g.eigenvalue (H n) (U n) (i n+1)) atTop (𝓝 0) →
      ∀ᶠ n in atTop, P (H n) (U n) (i n+1)) :
    ∃ δ : ℝ, 0 < δ ∧ Small fun h => ∀ u, g.BoundedLayer A B h u →
      ∀ i : ℕ, 1 ≤ i → |g.eigenvalue h u i| ≤ δ → P h u i := by
  by_contra! hn
  have bad (n : ℕ) : ∃ h ∈ Ioo 0 (1/((n:ℝ)+1)), ∃ u, g.BoundedLayer A B h u ∧
      ∃ i : ℕ, |g.eigenvalue h u (i+1)| ≤ 1/((n:ℝ)+1) ∧ ¬ P h u (i+1) := by
    have hh := hn (1/((n:ℝ)+1)) (by positivity)
    unfold Small at hh
    push Not at hh
    obtain ⟨h,h₁,u,hs,i,hi,he,hp⟩ := hh (1/((n:ℝ)+1)) (by positivity)
    cases i with
    | zero => omega
    | succ i => exact ⟨h,h₁,u,hs,i,he,hp⟩
  choose H hH U hU i he hn using bad
  have hs : g.SequenceBound A B H U :=
    ⟨shrink (fun n => (hH n).1) (fun n => (hH n).2.le),Eventually.of_forall hU⟩
  have ht : Tendsto (fun n => g.eigenvalue (H n) (U n) (i n+1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) he tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,h⟩ := (hu H U hs i ht).exists
  exact hn n h

theorem indexed (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hξ : GaussianCutoff ξ) :
    ∃ δ : ℝ, 0 < δ ∧ Small fun h => ∀ u, g.BoundedLayer A B h u →
      ∀ i : ℕ, 1 ≤ i → |g.eigenvalue h u i| ≤ δ → Correct g c ξ h u i := by
  apply uniform
  intro H U hs i ht
  obtain ⟨R,hr⟩ := SectionCut.sections hc hg hu hB hs
  filter_upwards [ScalarRow.ready hc hg hu hB hs hr hξ ht,LevelEnergy.families hg hs hr]
    with n hn hf
  exact ScalarCut.correct hf.some hn

end Tangential.TraceWindow
