module
public import Proofs.PowerRank.Balance

/-! Transport the mass gap and the moment functionals from a centered representative. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}


def original (c : Cells) (x : ℝ) : PowerForm.D →ₗ[ℝ] Jet :=
  (DeformMove.slide (-x)).toLinearMap.comp ((WholeGap.zoom c.unitScale⁻¹).comp jetMap)

lemma original_form (hc : c.Lines) (f : PowerForm.D) (x : ℝ) :
    CellForm none (original c x f) :=
  WholeGap.translate (WholeGap.zoom_plane (inv_pos.mpr hc.unitScale_pos) (PowerForm.form f)) _

lemma shift_mass (v : Jet) (x : ℝ) : cellMass none (DeformMove.slide x v) = cellMass none v := by
  simp only [cellMass,sqMass,region,Measure.restrict_univ]
  exact (move_preserving x).integral_comp (move_embedding _) (fun p => v.1 p ^ 2)

lemma transport (hc : c.Lines) (hw : W = shift X x)
    (h : δ * cellMass none (original c x f) ≤ cellQ none (c.U X) (original c x f)) :
    δ * c.unitScale^2 * mass f f ≤ frozenQ c W (jet f) := by
  let v := original c x f
  have he : WholeGap.zoom c.unitScale (DeformMove.slide x v) = jet f := by
    have hv : DeformMove.slide x v = WholeGap.zoom c.unitScale⁻¹ (jet f) :=
      (DeformMove.slide x).apply_symm_apply _
    rw [hv,WholeGap.zoom_back hc.unitScale_pos]
  have ht : δ * cellMass none (DeformMove.slide x v) ≤
      cellQ none (c.U W) (DeformMove.slide x v) := by
    rw [hw,show c.U (shift X x) = shift (c.U X) x from rfl,shift_mass,
      DeformMove.slide_q]
    exact h
  have hh := WholeGap.scaled_gap hc ht
  rw [he] at hh
  rw [mass_diag]
  exact hh

lemma turned (hc : c.Lines) (hw : PositiveCell c.upper W) (hx : PositiveCell c.upper X)
    (h : W = shift X x) (hz : ∀ s, dy X (s,z) = 0) :
    proj R (dy (c.normalized W)) ((z-x)/c.unitScale) = 0 := by
  have he : c.unitScale * ((z-x)/c.unitScale) + x = z := by
    rw [mul_div_cancel₀ _ hc.unitScale_pos.ne',sub_add_cancel]
  rw [LiftGap.translated hc hw,h,dy_shift (hx.1.1.differentiable (by decide))]
  simp only [proj,dilate,Pi.smul_apply,smul_eq_mul,shift,he,hz,mul_zero,zero_mul,integral_zero]

end Tangential.PowerRank
