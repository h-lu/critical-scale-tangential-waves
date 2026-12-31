module
public import Proofs.PowerRank.Moments

/-! Sum the period gaps on the plane and transfer them back to a translated normalized wave. -/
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

lemma wave_gap (e : Model c W R ρ k d) (hx : W = shift X x) (hT : Wave c.upper X T)
    (L : Jet →ₗ[ℝ] (Fin 2 → ℝ))
    (hl : ∀ v, StripTest (slab T) v → L v = 0 →
      δ * sqMass (slab T) v.1 ≤ EvenGap.Q (slab T) (c.U X) v)
    (hf : f ∈ supported (unionBand c x T s)) (hz : moments c x T s L f = 0) :
    δ * c.unitScale^2 * mass f f ≤ frozenQ c W (jet f) := by
  have hc := e.planar.1
  have hX := (hc.matched_iff _).mpr (.inr hT.1)
  have hv := original_form hc f x
  apply transport hc hx
  have he := WholeGap.integral_cost (a:=δ) (hv.int_density hX) hv.int_mass
  change (∫ p in univ, WholeGap.cost δ (c.U X) (original c x f) p) =
    cellQ none (c.U X) (original c x f) - δ * cellMass none (original c x f) at he
  rw [Measure.restrict_univ] at he
  rw [← sub_nonneg,← he]
  apply WholeGap.partition hT.2.1 (WholeGap.cost_int hv hX)
  intro i
  have hp : shift (c.U X) (i • T) = c.U X := by
    change c.U (shift X (i • T)) = _
    rw [hT.2.2.1.smul_int i]
  have hh : shift (WholeGap.cost δ (c.U X) (original c x f)) (i • T) =
      WholeGap.cost δ (c.U X) (tile c x T i f) := by
    change WholeGap.cost δ (shift (c.U X) (i • T)) (tile c x T i f) = _
    rw [hp]
  rw [hh]
  by_cases hi : i ∈ s
  · exact tile_gap hc hX L hl hz hi
  exact (tile_empty hc hf hi).symm.le

lemma one_period (hc : c.Planar) (hT : Wave c.upper X T) :
    ∃ δ > 0, DeformGap.RealRank (slab T) (c.U X) δ := by
  have hb : GrowthGap.Base c X := Or.inr ⟨T,hT⟩
  have hr := (hb.range hc 0).2
  rw [shift_zero] at hr
  obtain ⟨δ,hδ,_,h⟩ := EvenGap.estimates hc (sub_pos.mpr hr)
  have ht : Wave c.upper X (2*(T/2)) := by rwa [mul_div_cancel₀ _ two_ne_zero]
  have he := h ht (by linarith)
  have hs := DeformGap.wave_rank (Ends.facts hc ht) he
  rw [mul_div_cancel₀ _ two_ne_zero] at hs
  exact ⟨δ,hδ,hs⟩

theorem wave (e : Model c W R ρ k d) (hw : PositiveCell c.upper W) (hv : Varies W)
    (hx : W = shift X x) (hT : Wave c.upper X T) : Ready mass e.A k d (scalar R) := by
  obtain ⟨δ,hδ,L,hL⟩ := one_period e.planar hT
  refine ready e (mul_pos hδ (sq_pos_of_pos e.planar.1.unitScale_pos)) ?_
  intro E hE b hb
  obtain ⟨s,hs⟩ := cover e.planar.1 hE hT.2.1 x
  exact ⟨_,hs,↥s × Fin 2,inferInstance,wave_trials e hw hv hx hT hb s,moments c x T s L,
    fun _ hf hz => wave_gap e hx hT L hL hf hz⟩

end Tangential.PowerRank
