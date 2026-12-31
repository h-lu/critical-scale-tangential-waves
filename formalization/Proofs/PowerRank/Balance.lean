module
public import Proofs.PowerTrial.Directions

/-! Match a finite family of scalar directions with the same number of controlling moments. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}

def Balanced (e : Model c W R ρ k d) (δ : ℝ) :=
  ∀ E : Submodule ℝ PowerForm.D, FiniteDimensional ℝ E → ∀ b > k,
    ∃ I, E ≤ supported I ∧ ∃ ι : Type, ∃ _ : Fintype ι,
      Rich e b I (Fintype.card ι) ∧ ∃ L : PowerForm.D →ₗ[ℝ] (ι → ℝ),
      ∀ f ∈ supported I, L f = 0 → δ * mass f f ≤ frozenQ c W (jet f)

lemma rank (e : Model c W R ρ k d) (h : Balanced e δ)
    (ha : a < ρ^2*δ+k) (hb : k < b) : Rank mass e.A (scalar R) a b := by
  intro E hE
  obtain ⟨I,hI,ι,hι,⟨S,hS,hs,ht,he,hq⟩,L,hL⟩ := h E hE b hb
  refine ⟨S,hS,hs,hq,fun P hP hp => ?_⟩
  rw [he,← finrank_pi ℝ]
  refine moment_rank mass_metric (hP.trans (sup_le hI ht)) ha hp L fun f hf hz => ?_
  rw [Model.A,shifted_apply,energy_diag]
  linarith only [mul_le_mul_of_nonneg_left (hL f hf hz) (sq_nonneg ρ)]

theorem ready (e : Model c W R ρ k d) (hδ : 0 < δ) (h : Balanced e δ) :
    Ready mass e.A k d (scalar R) := by
  have hg : k < ρ^2 * δ + k := lt_add_of_pos_left _ (mul_pos (sq_pos_of_pos e.pos) hδ)
  obtain ⟨a,h₁,h₂⟩ := exists_between hg
  obtain ⟨b,h₃,h₄⟩ := exists_between (lt_min h₁ e.gap)
  obtain ⟨s,h₅,h₆⟩ := exists_between h₃
  exact ranked mass_metric e.metric e.dominates e.shift h₁ (lt_min_iff.mp h₄).1 h₆
    (e.shift.trans h₃) (lt_min_iff.mp h₄).2 (rank e h h₂ h₅)

end Tangential.PowerRank
