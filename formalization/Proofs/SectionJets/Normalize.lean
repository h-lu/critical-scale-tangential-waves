module
public import Proofs.SectionJets.Mass

/-! Normalization on a family of regular section germs preserves uniform normal decay. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {ι : Type*} {l : Filter ι} {F N R : ι → Field} {a δ : ℝ}

lemma EstimateAt.quotient (h : EstimateAt l a F) (hN : EstimateAt l a N) (ha : 0 < a)
    (hf : ∀ n, SmoothRapid (F n)) (hn : ∀ n, SmoothRapid (N n))
    (hr : ∀ n, ContDiff ℝ ∞ (R n)) (hδ : 0 < δ)
    (hl : ∀ᶠ n in l, δ ≤ size (N n) 0)
    (he : ∀ i, ∀ᶠ n in l, ∀ s, ∃ σ : ℝ, |σ| = 1 ∧
      (fun t => dx^[i] (R n) (s,t)) =ᶠ[𝓝 0] fun t =>
        σ * (invLength (sectionSq (N n)) t * dx^[i] (F n) (s,t))) :
    EstimateAt l a R := by
  intro i j
  have dp := hl.mono fun n ht =>
    invLength_smooth (hn n).sq_smooth (Real.sqrt_pos.mp (hδ.trans_le ht))
  have hi := lift (inverse (fun n => (hn n).sq_smooth) hδ hl (hN.mass ha hn) j)
  have hr' : Regular (sections l) (fun p => invLength (sectionSq (N p.1))) :=
    sections_iff.mpr (dp.mono fun _ ht _ => ht)
  have hj := hi.mul (h.column_jets hf i j) hr' (column_reg hf i)
  rw [one_mul] at hj
  obtain ⟨C,hC,b⟩ := hj j le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [he i,dp,sections_iff.mp b] with n hn hp hb s
  obtain ⟨σ,hσ,he'⟩ := hn s
  have df := hp.mul (((hf n).ix i).line s).contDiffAt
  rw [derivatives_commute (hr n),iter_y]
  change |iteratedDeriv j (fun t => dx^[i] (R n) (s,t)) 0| ≤ _
  rw [he'.iteratedDeriv_eq,iteratedDeriv_const_mul σ (df.of_le (by simp)),
    abs_mul,hσ,one_mul]
  exact hb s

lemma EstimateAt.normalize (h : EstimateAt l a F) (ha : 0 < a)
    (hf : ∀ n, SmoothRapid (F n)) (hr : ∀ n, ContDiff ℝ ∞ (R n)) (hδ : 0 < δ)
    (hl : ∀ᶠ n in l, δ ≤ size (F n) 0)
    (he : ∀ᶠ n in l, NormalizedNear (F n) (R n) 0) : EstimateAt l a R :=
  h.quotient h ha hf hf hr hδ hl fun i =>
    he.mono fun n ht s => ht.horizontal (hf n) s i

end Tangential.SectionJets
