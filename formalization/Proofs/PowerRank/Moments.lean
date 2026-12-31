module
public import Proofs.PowerRank.Pieces

/-! Two moment constraints per selected period. Outside those periods the entire test jet vanishes. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}

variable {i j : ℤ} {s : Finset ℤ} {l : ℝ}

def tile (c : Cells) (x T : ℝ) (i : ℤ) : PowerForm.D →ₗ[ℝ] Jet :=
  (DeformMove.slide (i • T)).toLinearMap.comp (original c x)

def moments (c : Cells) (x T : ℝ) (s : Finset ℤ) (L : Jet →ₗ[ℝ] (Fin 2 → ℝ)) :
    PowerForm.D →ₗ[ℝ] (↥s × Fin 2 → ℝ) where
  toFun f j := L (tile c x T j.1.val f) j.2
  map_add' u v := by ext; simp
  map_smul' r u := by ext; simp

lemma tile_gap (hc : c.Lines) (hX : Matched (c.U X))
    (L : Jet →ₗ[ℝ] (Fin 2 → ℝ))
    (hl : ∀ v, StripTest (slab T) v → L v = 0 →
      δ * sqMass (slab T) v.1 ≤ EvenGap.Q (slab T) (c.U X) v)
    (hz : moments c x T s L f = 0) (hi : i ∈ s) :
    0 ≤ ∫ p in slab T, WholeGap.cost δ (c.U X) (tile c x T i f) p := by
  have hv : CellForm none (tile c x T i f) := WholeGap.translate (original_form hc f x) _
  have ha := EvenGap.restrict_test isOpen_univ (Ends.slab_o T) (subset_univ _)
    (show StripTest univ (tile c x T i f) from ⟨hv.1,hv.2.1⟩)
  have he : L (tile c x T i f) = 0 := funext fun j => congrFun hz (⟨i,hi⟩,j)
  rw [WholeGap.integral_cost (ha.2.int_density hX) ha.2.1.integrable_mass]
  exact sub_nonneg.mpr (hl _ ha he)

lemma tile_empty (hc : c.Lines) (hf : f ∈ supported (unionBand c x T s)) (hi : i ∉ s) :
    (∫ p in slab T, WholeGap.cost δ U (tile c x T i f) p) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p hp
  let y := c.unitScale⁻¹*(p.2+i • T + -x)
  have hy : y = point c x (p.2+i • T) := by
    rw [point,div_eq_inv_mul,sub_eq_add_neg]
  have hb : y ∈ block c x T i := by
    rw [hy]
    exact ⟨point_mono hc x (lt_add_of_pos_left _ hp.1),
      point_mono hc x (add_lt_add_left hp.2 _)⟩
  have ho : y ∉ unionBand c x T s := fun h => hi (h i hb)
  obtain ⟨hv,h₁,h₂⟩ := Lives.jet hf (c.unitScale⁻¹*p.1,y) ho
  let u := tile c x T i f
  have hv' : u.1 p = 0 := hv
  have h₁' : u.2.1 p = 0 := mul_eq_zero_of_right c.unitScale⁻¹ h₁
  have h₂' : u.2.2 p = 0 := mul_eq_zero_of_right c.unitScale⁻¹ h₂
  change WholeGap.cost δ U u p = 0
  simp [WholeGap.cost,density,hv',h₁',h₂']

end Tangential.PowerRank
