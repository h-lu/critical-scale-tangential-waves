module
public import Proofs.IndexTube.Cover
public import Proofs.WaveCut.Span
public import Proofs.Levels.Spectrum

/-! On the actual tile the two forms are the exact physical energies at thresholds h and zero. -/
@[expose] public noncomputable section
namespace Tangential.IndexSpectrum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube IndexTube

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j m : ℕ} {C B T R l : ℝ} {L : Steps} {U : Solutions} {H : Line}

open WaveCut TubeMeasure

lemma scale_cost (hg : g.Admissible) (hx : x ∈ WaveTube.strip g h)
    (hf : ContDiffOn ℝ ∞ f g.Ω) (V : Field) (l : ℝ) :
    weighted g h (pcost h V l f) x =
      h^2 * (jac g h x * dx (read g h f) x ^ 2 + (jac g h x)⁻¹ * dy (read g h f) x ^ 2 +
        (jac g h x * (read g h V x - l)) * (read g h f x)^2) := by
  have hj := (jac_pos hg hx).ne'
  rw [weighted,read_cost hg hx hf,cost]
  field_simp

lemma at_lower (hg : g.Admissible) (hx : x ∈ WaveTube.strip g h)
    (hf : ContDiffOn ℝ ∞ f g.Ω) :
    weighted g h (pcost h (g.potential h u) h f) x =
      h^2 * (coeff g h u).E (coeff g h u).lo (read g h f) x := by
  rw [scale_cost hg hx hf]
  rfl

lemma at_upper (hg : g.Admissible) (hx : x ∈ WaveTube.strip g h)
    (hf : ContDiffOn ℝ ∞ f g.Ω) (he : read g h f =ᶠ[𝓝 x] v) :
    weighted g h (pcost h (g.potential h u) 0 f) x =
      h^2 * (coeff g h u).E (coeff g h u).hi v x := by
  rw [scale_cost hg hx hf,sub_zero,he.eq_of_nhds,(TubeLap.dx_congr he).eq_of_nhds,
    (TubeLap.dy_congr he).eq_of_nhds]
  rfl

lemma restricted (b : Wall.System g h u) (hg : g.Admissible)
    (he : ∀ x ∈ g.Ω \ zone g, h ≤ g.potential h u x)
    (hf : ContDiffOn ℝ ∞ f g.Ω) (hl : g.BelowLevel h u h (jet f)) :
    IntegrableOn ((coeff g h u).E (coeff g h u).lo (read g h f)) (tile g h) ∧
    (∫ x in tile g h, (coeff g h u).E (coeff g h u).lo (read g h f) x) < 0 := by
  have ht : Tube g h := ⟨hg,b.positive⟩
  have hi := (domain_integral b hl.1 h).1
  have hn := (part_le hg.isOpen.measurableSet (zone_open hg).measurableSet
    (zone_subset hg) hi (fun x hx => pcost_nonneg (he x hx) _ _)).trans_lt ((domain_below b hl.1).mp hl)
  have hj := pull_int ht (hi.mono_set (zone_subset hg))
  rw [area ht] at hn
  have heq : weighted g h (pcost h (g.potential h u) h f) =ᵐ[volume.restrict (tile g h)]
      fun x => h^2 * (coeff g h u).E (coeff g h u).lo (read g h f) x := by
    filter_upwards [ae_restrict_mem tile_measurable] with x hx
    exact at_lower hg (tile_strip hx) hf
  rw [integral_congr_ae heq,integral_const_mul] at hn
  refine ⟨?_,neg_of_mul_neg_right hn (sq_nonneg h)⟩
  exact ((hj.const_mul (h^2)⁻¹).congr (heq.mono fun x hx => by
    dsimp only at hx ⊢
    rw [hx,inv_mul_cancel_left₀ (sq_pos_of_pos b.positive).ne']))

end Tangential.IndexSpectrum
