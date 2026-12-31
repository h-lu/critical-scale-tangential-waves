module
public import Proofs.DeformMove.Change

/-! Translations and dilation on both representatives of the plane domain. -/
@[expose] public noncomputable section
namespace Tangential.DeformMove
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open WholeGap DeformGap Deformation

variable {c : Cells} {r : ℝ} {v : Jet} {Z f g : Field}

def slide (a : ℝ) : Jet ≃ₗ[ℝ] Jet where
  toFun v := shiftJet v a
  invFun v := shiftJet v (-a)
  left_inv v := by ext <;> simp [shiftJet,shift]
  right_inv v := by ext <;> simp [shiftJet,shift]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def size (hr : 0 < r) : Jet ≃ₗ[ℝ] Jet where
  toFun := zoom r
  invFun := zoom r⁻¹
  left_inv v := by simpa only [inv_inv] using zoom_back (inv_pos.mpr hr) v
  right_inv v := zoom_back hr v
  map_add' := (zoom r).map_add
  map_smul' := (zoom r).map_smul

lemma shift_link (a : ℝ) :
    shift g a =ᵐ[volume] reflect (shift Z a) (shift f a) ↔ g =ᵐ[volume] reflect Z f := by
  change shift g a =ᵐ[volume] shift (reflect Z f) a ↔ _
  refine ⟨fun h => ?_,fun h => (move_preserving a).quasiMeasurePreserving.ae h⟩
  have he : shift (shift g a) (-a) =ᵐ[volume] shift (shift (reflect Z f) a) (-a) :=
    (move_preserving (-a)).quasiMeasurePreserving.ae h
  rwa [← shift_add,← shift_add,neg_add_cancel,shift_zero,shift_zero] at he

lemma scale_link (hc : c.Lines) :
    dilate g c.unitScale =ᵐ[volume] reflect (rescaled c Z) (dilate f c.unitScale) ↔
      g =ᵐ[volume] reflect Z f := by
  rw [reflection hc]
  have hr := hc.unitScale_pos
  refine ⟨fun h => ?_,fun h => (ae_scale hr).ae h⟩
  have he (f : Field) : dilate (dilate f c.unitScale) c.unitScale⁻¹ = f := by
    ext p; simp [dilate,hr.ne']
  have hh : dilate (dilate g c.unitScale) c.unitScale⁻¹ =ᵐ[volume]
      dilate (dilate (reflect Z f) c.unitScale) c.unitScale⁻¹ :=
    (ae_scale (inv_pos.mpr hr)).ae h
  rwa [he,he] at hh

lemma slide_form (a : ℝ) : CellForm none (slide a v) ↔ CellForm none v := by
  refine ⟨fun h => ?_,fun h => translate h _⟩
  have hh : CellForm none ((slide a).symm (slide a v)) := translate h (-a)
  rwa [LinearEquiv.symm_apply_apply] at hh

lemma size_form (hr : 0 < r) : CellForm none (size hr v) ↔ CellForm none v := by
  refine ⟨fun h => ?_,fun h => zoom_plane hr h⟩
  have hh : CellForm none ((size hr).symm (size hr v)) := zoom_plane (inv_pos.mpr hr) h
  rwa [LinearEquiv.symm_apply_apply] at hh

lemma slide_q (U : Field) (a : ℝ) (v : Jet) :
    cellQ none (shift U a) (slide a v) = cellQ none U v := by
  rw [q_eq,q_eq]
  simp only [region,Measure.restrict_univ]
  exact (move_preserving a).integral_comp (move_embedding _) (density U v)

lemma real_slide (Z U : Field) (a η : ℝ) :
    Change ((slide a).prodCongr (slide a))
      (planeD Z) planeMass (realQ U η)
      (planeD (shift Z a)) planeMass (realQ (shift U a) η) 1 := by
  refine ⟨one_pos,fun v => ?_,fun v _ => ?_,fun v _ => ?_⟩
  · exact and_congr (slide_form a) (and_congr (slide_form a) (shift_link a))
  · rw [one_mul]
    unfold planeMass sqMass
    simp only [Measure.restrict_univ]
    exact (move_preserving a).integral_comp (move_embedding _) (fun p => v.1.1 p ^ 2)
  · exact congrArg₂ (mean η) (slide_q U a v.1) (slide_q U a v.2)

lemma real_size (hc : c.Lines) (Z W : Field) (η : ℝ) :
    Change ((size hc.unitScale_pos).prodCongr (size hc.unitScale_pos))
      (planeD Z) planeMass (realQ (c.U W) η)
      (planeD (rescaled c Z)) planeMass (planeQ c W η) (c.unitScale^2)⁻¹ := by
  have hr := hc.unitScale_pos
  refine ⟨by positivity,fun v => ?_,fun v _ => ?_,fun v _ => ?_⟩
  · exact and_congr (size_form hr) (and_congr (size_form hr) (scale_link hc))
  · exact mass hr MeasurableSet.univ v.1
  · exact congrArg₂ (mean η) (q hc W MeasurableSet.univ v.1) (q hc W MeasurableSet.univ v.2)

end Tangential.DeformMove

