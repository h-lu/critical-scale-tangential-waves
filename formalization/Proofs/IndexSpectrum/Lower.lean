module
public import Proofs.IndexSpectrum.Seam

/-! Compact lower directions descend to genuine tests on the physical domain and retain strict negativity. -/
@[expose] public noncomputable section
namespace Tangential.IndexSpectrum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube IndexTube

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j m : ℕ} {C B T R l : ℝ} {L : Steps} {U : Solutions} {H : Line}

open TubeMeasure WaveCut

def descend (hg : g.Admissible) (hh : 0 < h) : Field →ₗ[ℝ] Field :=
  (lift g h).comp (wrap (div_pos hg.length hh))

lemma descended (hg : g.Admissible) (hh : 0 < h) (hs : 2*√h < g.r₀)
    (hf : testOn (rect (1/√h) 0 (g.ell/h)) f) :
    testOn g.Ω (descend hg hh f) :=
  (compact hg hh hf).test ⟨hg,hh⟩ hs

lemma whole (hg : g.Admissible) (hh : 0 < h) (hs : 2*√h < g.r₀)
    (hf : testOn (rect (coeff g h u).inner 0 (g.ell/h)) f) :
    (∫ x in g.Ω, pcost h (g.potential h u) 0 (descend hg hh f) x) =
      h^2 * ∫ x, (coeff g h u).E (coeff g h u).hi f x := by
  have ht : Tube g h := ⟨hg,hh⟩
  have hc := compact hg hh hf
  have hz : ∀ x ∈ g.Ω \ zone g, pcost h (g.potential h u) 0 (descend hg hh f) x = 0 :=
    fun _ hx => pcost_zero (hc.vanish ht hs hx.2) _ _ _
  have hm : tsupport f ⊆ tile g h := by
    rw [← tile_eq (u:=u) hh]
    exact fun _ hx => ⟨lt_of_lt_of_le (hf.2.2 hx).1 (smaller hh hs),(hf.2.2 hx).2⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hg.isOpen.measurableSet
    (zone_subset hg) hz,area ht,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=tile g h)
      (fun x hx => (coeff g h u).off (coeff g h u).hi (mt (@hm x) hx)),← integral_const_mul]
  apply setIntegral_congr_fun tile_measurable
  intro x hx
  exact at_upper hg (tile_strip hx) (descended hg hh hs hf).1.contDiffOn
    ((hc.nearby ht (tile_strip hx)).trans (wrap_interior _ f hx.2))

lemma directions {E : ℕ} (F : (Fin E → ℝ) →ₗ[ℝ] Field)
    (hd : ∀ q, Differentiable ℝ (F q))
    (hb : ∀ q, q ≠ 0 → g.BelowLevel h u 0 (jet (F q))) :
    Directions ℝ (g.BelowLevel h u 0) E := by
  refine ⟨fun k => jet (F (Pi.single k 1)),fun q hq => ?_⟩
  have he : ∑ k, q k • (Pi.single k 1 : Fin E → ℝ) = q := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← jet_sum _ _ _ (fun k => hd (Pi.single k 1))]
  simp_rw [← map_smul,← map_sum,he]
  exact hb q hq

lemma lower (b : Wall.System g h u) (hg : g.Admissible) (hs : 2*√h < g.r₀)
    (hi : (coeff g h u).Lower 0 (g.ell/h) i) :
    Directions ℝ (g.BelowLevel h u 0) i := by
  obtain ⟨F,hF,hn⟩ := hi
  have hh := b.positive
  refine directions ((descend hg hh).comp F)
    (fun q => (descended hg hh hs (hF q)).1.differentiable (by simp)) ?_
  intro q hq
  have hj := Wall.test_form hg.isOpen ⟨_,descended hg hh hs (hF q)⟩
  apply (domain_below b (f:=descend hg hh (F q)) hj).mpr
  rw [whole hg hh hs (hF q)]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hh) (hn q hq)

end Tangential.IndexSpectrum
