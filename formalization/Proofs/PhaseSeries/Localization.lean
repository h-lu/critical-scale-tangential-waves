module
public import Proofs.PhaseSeries.Small

/-! A countable family of compact localizations with the same coefficients in a neighborhood of each point. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSeries
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → ℝ} {x : E} {ζ : Line}
  {i j k m n : ℕ} {δ a C r R : ℝ}

variable [FiniteDimensional ℝ E]

lemma localize (ho : IsOpen U) {f : ℕ → E → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ∃ F : ℕ → ℕ → E → ℝ,
      (∀ j i, ContDiff ℝ ∞ (F j i) ∧ HasCompactSupport (F j i)) ∧
      ∀ x ∈ U, ∃ j, ∀ᶠ y in 𝓝 x, ∀ i, F j i y = f i y := by
  let Ω : TopologicalSpace.Opens E := ⟨U,ho⟩
  have : LocallyCompactSpace Ω := ho.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  choose ψ hψ hr h1 hc hs using K.exists_contDiff_cutoff
  refine ⟨fun j i y => ψ j y * f i y,fun j i => ?_,fun x hx => ?_⟩
  · have hsub : tsupport (ψ j) ⊆ U := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := hs j hy
      exact z.property
    exact ⟨(hf i).contDiff_smul_of_tsupport_subset ho (hψ j).contDiffOn hsub,
      (hc j).mul_right⟩
  obtain ⟨j,hj⟩ := K.exists_mem ⟨x,hx⟩
  refine ⟨j,?_⟩
  have he : (ψ j) ⁻¹' {1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
    (h1 j (mem_image_of_mem _ hj))
  filter_upwards [he] with y hy i
  rw [show ψ j y = 1 from hy,one_mul]

end Tangential.PhaseSeries
