module
public import Proofs.WaveTube.Coordinates
public import Proofs.TubeMeasure.Volume

/-! Exact change of variables on the physical tube with both factors of the small scale. -/
@[expose] public noncomputable section
namespace Tangential.WaveTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}


lemma map_slow (hh : 0 < h) :
    Measure.map (slow h) volume = ENNReal.ofReal h⁻¹ • volume := by
  change Measure.map (Prod.swap ∘ stretchPt h) volume = _
  rw [← Measure.map_map measurable_swap (measurable_stretch h),map_stretch_plane hh,
    Measure.map_smul,Measure.volume_eq_prod,Measure.prod_swap]
  exact measurable_swap.aemeasurable

lemma map_tile (g : Geometry) (hh : 0 < h) :
    Measure.map (slow h) (volume.restrict (tile g h)) =
      ENNReal.ofReal h⁻¹ • volume.restrict (panel g h) := by
  let S := Ioo (0:ℝ) g.ell ×ˢ normalSet g h
  have hs : MeasurableSet S := measurableSet_Ioo.prod normal_open.measurableSet
  have he : slow h ⁻¹' S = tile g h := by
    ext x
    simp only [S,tile,mem_preimage,mem_prod,slow,mem_Ioo,mul_pos_iff_of_pos_left hh,
      lt_div_iff₀' hh,and_comm]
  have hm : volume.restrict S = volume.restrict (panel g h) := by
    change (volume.prod volume).restrict S = (volume.prod volume).restrict _
    rw [show S = Ioo (0:ℝ) g.ell ×ˢ normalSet g h from rfl,panel,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ico]
  rw [← he,← Measure.restrict_map (show Measurable (slow h) from (change hh).measurable) hs,
    map_slow hh,Measure.restrict_smul,hm]

def weighted (g : Geometry) (h : ℝ) (f : Field) : Field :=
  fun x => h^2 * (jac g h x*f (place g h x))

lemma area (b : Tube g h) (f : Field) :
    (∫ x in zone g, f x) = ∫ x in tile g h, weighted g h f x := by
  let G := fun p => h * factor g h p * f (chart g h p)
  have he := (change b.pos).measurableEmbedding.integral_map (μ:=volume.restrict (tile g h)) G
  change (∫ p, G p ∂Measure.map (slow h) _) = ∫ x in tile g h, G (slow h x) at he
  rw [map_tile g b.pos,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr b.pos).le,
    smul_eq_mul] at he
  have hw : weighted g h f = fun x => h * G (slow h x) := by
    funext x
    simp only [weighted,jac,place,G]
    ring
  rw [b.volume_eq,hw,integral_const_mul,← he,mul_inv_cancel_left₀ b.pos.ne']
  
lemma pull_int (b : Tube g h) (hf : IntegrableOn f (zone g)) :
    IntegrableOn (weighted g h f) (tile g h) := by
  let G := fun p => h * factor g h p * f (chart g h p)
  have hi : Integrable G (Measure.map (slow h) (volume.restrict (tile g h))) := by
    rw [map_tile g b.pos]
    exact ((b.integrable f).mp hf).smul_measure ENNReal.ofReal_ne_top
  refine ((hi.comp_measurable (show Measurable (slow h) from
    (change b.pos).measurable)).const_mul h).congr (Eventually.of_forall fun x => ?_)
  simp only [weighted,jac,place,G,Function.comp_apply]
  ring

end Tangential.WaveTube
