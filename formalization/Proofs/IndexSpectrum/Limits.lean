module
public import Proofs.IndexSpectrum.Lower

/-! The same physical index and classical nullity satisfy every two-sided tube bracket and both limits. -/
@[expose] public noncomputable section
namespace Tangential.IndexSpectrum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube IndexTube

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j m : ℕ} {C B T R l : ℝ} {L : Steps} {U : Solutions} {H : Line}

lemma realize (hg : g.Admissible) (hu : g.Solution h u) (hs : 2*√h < g.r₀)
    (he : ∀ x ∈ g.Ω \ TubeMeasure.zone g, h ≤ g.potential h u x) :
    ∃ D R, g.Index h u D ∧ g.Nullity h u R ∧ Realizes (coeff g h u) (g.ell/h) D R := by
  obtain ⟨b⟩ := Wall.system_of_smooth hg hu.1 (hu.potential_smooth hg)
  obtain ⟨w⟩ := b.resolution
  have ho := w.spectrum
  obtain ⟨D,hd,hD⟩ := ho.2.2.2.1 0
  obtain ⟨R,hr,hR⟩ := ho.2.2.2.2 0
  refine ⟨D,R,hD,hR,fun i j hi hj => ⟨?_,total_le ho.1 hd hr
    (hu.1.trans_le (upper w hg he hj))⟩⟩
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    have h₁ := (w.below_iff (a:=0) i).mp (lower b hg hs hi)
    by_contra! h₂
    exact hD.2 ((w.below_iff D).mpr ((w.mono (Nat.le_of_lt_succ h₂)).trans_lt h₁))

lemma sequence (hg : g.Admissible) (hu : g.Upper c A) (hb : 0 < B)
    (hs : g.SequenceBound A B L U) :
    ∃ D R : ℕ → ℕ, ∀ᶠ n in atTop,
      g.Index (L n) (U n) (D n) ∧ g.Nullity (L n) (U n) (R n) ∧
      Realizes (seq g L U n) (g.ell/L n) (D n) (R n) := by
  choose! D R h using fun n (hn : g.Solution (L n) (U n)) (h₁ : 2*√(L n) < g.r₀)
    (h₂ : ∀ x ∈ g.Ω \ TubeMeasure.zone g, L n ≤ g.potential (L n) (U n) x) =>
      realize hg hn h₁ h₂
  refine ⟨D,R,?_⟩
  filter_upwards [hs.2,small hg hs.1,exterior hg hu hb hs] with n hn h₁ h₂
  exact h n hn.1 h₁ h₂

lemma limits (d : Built g c A I₀) (hb : 0 < B) (hs : g.SequenceBound A B L U)
    (ht : g.StressLimits c A L U H) : g.CountLimits c L U H := by
  obtain ⟨D,R,hr⟩ := sequence d.geo d.upper hb hs
  have h₁ := IndexSum.squeeze (covers d hb hs ht) (density_cont d ht) hs.1 d.geo.length d.act.lines
    (bounds d.geo d.upper hb hs) (outer_limit d.geo hs.1) (hr.mono fun _ hh => hh.2.2)
  rw [density_integral] at h₁
  exact ⟨D,R,hr.mono fun _ hh => ⟨hh.1,hh.2.1⟩,h₁.1,h₁.2,
    fun hz => IndexTube.zero d ht (tendsto_nhds_unique h₁.1 hz)⟩

end Tangential.IndexSpectrum
