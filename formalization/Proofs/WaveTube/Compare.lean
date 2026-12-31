module
public import Proofs.WaveTube.Measure

/-! Integral comparison in either direction, retaining arbitrary nonnegative exterior energy. -/
@[expose] public noncomputable section
namespace Tangential.WaveTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}


lemma part_le {S T : Set Pt} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (h : T ⊆ S) (hi : IntegrableOn f S) (hp : ∀ x ∈ S \ T, 0 ≤ f x) :
    (∫ x in T, f x) ≤ ∫ x in S, f x := by
  have hh := setIntegral_nonneg (μ:=volume) (hs.diff ht) hp
  rw [setIntegral_sdiff ht hi h] at hh
  exact sub_nonneg.mp hh

lemma into_domain (b : Tube g h) (hf : IntegrableOn f g.Ω)
    (hg : IntegrableOn u (slab (g.ell/h))) (hz : ∀ x ∈ g.Ω \ zone g, f x = 0)
    (hp : ∀ x ∈ slab (g.ell/h) \ tile g h, 0 ≤ u x)
    (hc : ∀ x ∈ strip g h, jac g h x * f (place g h x) ≤ u x) :
    (∫ x in g.Ω, f x) ≤ h^2 * ∫ x in slab (g.ell/h), u x := by
  have hm := zone_subset b.geo
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero b.geo.isOpen.measurableSet hm hz,area b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (part_le (CylStart.slab_meas _)
    tile_measurable tile_slab hg hp) (sq_nonneg h))
  rw [← integral_const_mul]
  exact setIntegral_mono_on (pull_int b (hf.mono_set hm)) ((hg.mono_set tile_slab).const_mul _)
    tile_measurable fun x hx => mul_le_mul_of_nonneg_left (hc x (tile_strip hx)) (sq_nonneg h)

lemma into_cylinder (b : Tube g h) (hf : IntegrableOn f g.Ω)
    (hg : IntegrableOn u (slab (g.ell/h))) (hp : ∀ x ∈ g.Ω \ zone g, 0 ≤ f x)
    (hz : ∀ x ∈ slab (g.ell/h) \ tile g h, u x = 0)
    (hc : ∀ x ∈ strip g h, u x ≤ jac g h x * f (place g h x)) :
    h^2 * (∫ x in slab (g.ell/h), u x) ≤ ∫ x in g.Ω, f x := by
  have hm := zone_subset b.geo
  refine le_trans ?_ (part_le b.geo.isOpen.measurableSet (zone_open b.geo).measurableSet hm hf hp)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (CylStart.slab_meas _) tile_slab hz,
    area b,← integral_const_mul]
  exact setIntegral_mono_on ((hg.mono_set tile_slab).const_mul _) (pull_int b (hf.mono_set hm))
    tile_measurable fun x hx => mul_le_mul_of_nonneg_left (hc x (tile_strip hx)) (sq_nonneg h)

lemma integral_eq (b : Tube g h) (hz : ∀ x ∈ g.Ω \ zone g, f x = 0)
    (hv : ∀ x ∈ slab (g.ell/h) \ tile g h, u x = 0)
    (hc : ∀ x ∈ strip g h, jac g h x * f (place g h x) = u x) :
    (∫ x in g.Ω, f x) = h^2 * ∫ x in slab (g.ell/h), u x := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero b.geo.isOpen.measurableSet
    (zone_subset b.geo) hz,area b,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (CylStart.slab_meas _) tile_slab hv,
    ← integral_const_mul]
  exact setIntegral_congr_fun tile_measurable fun x hx => congrArg (h^2 * ·) (hc _ (tile_strip hx))

end Tangential.WaveTube
