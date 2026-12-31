module
public import Proofs.ModeLocate.Sides

/-! The marked section stays in a bounded cell window, and the limit has the required nonvanishing and orientation. -/
@[expose] public noncomputable section
namespace Tangential.ModeLocate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModePeak ModeWindow ModeWeight ModeCompact ModeScale
open Wall.Blowup

variable {g : Geometry} {c : Cells} {h a b₀ ρ y s t L η : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {T : ℕ → Line} {σ : Line}
  {H M D : Steps} {Q : ℕ → Pt} {U V F : Solutions} {f W R : Field} {p : Pt}

variable (e : Window P H U V b T M Q ρ (σ (c.stress W 0)) f)
  (k : ModeReverse.Limit c W R η (dilate f ρ⁻¹)) (hσ : Rate c σ)

include e k hσ

theorem bounded : ∃ x y, ∀ᶠ n in atTop, displacement H M Q n ∈ Icc x y := by
  have ha := mul_pos b.apos (inv_pos.mpr e.unit)
  have h₁ : ∃ x, ∀ᶠ n in atTop, x ≤ displacement H M Q n := by
    by_contra! hn
    exact k.exclude hσ ha (e.right hn)
  have h₂ : ∃ y, ∀ᶠ n in atTop, displacement H M Q n ≤ y := by
    by_contra! hn
    exact k.exclude_back hσ ha (e.left hn)
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  exact ⟨x,y,hx.and hy⟩

theorem locate :
    GrowthConclusion R (dilate f ρ⁻¹) η (σ (c.stress W 0)) ∧
    ∃ z : ℝ, ∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (fun n => ρ * displacement H M Q (N n)) atTop (𝓝 z) := by
  have ha := mul_pos b.apos (inv_pos.mpr e.unit)
  obtain ⟨x,y,h⟩ := bounded e k hσ
  obtain ⟨z,_,N,hN,ht⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  exact ⟨k.conclusion hσ ha e.absolute,ρ*z,N,hN,ht.const_mul ρ⟩

end Tangential.ModeLocate
