module
public import Proofs.LiftGap.Half

/-! Transport the two jets together under shifts and reflections of the strip. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {c : Cells} {S : Set Pt} {W X U : Field} {T d : ℝ} {v w : Jet}

lemma Move.shifted (h : Move X v w) (a : ℝ) :
    Move (shift X a) (shiftJet v a) (shiftJet w a) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨fun t => p (t+a),⟨hp.1.comp (contDiff_id.add contDiff_const),
    hp.2.comp_homeomorph (Homeomorph.addRight a)⟩,?_⟩
  ext x
  simp only [shiftJet,shift,he,Pi.add_apply,Pi.mul_apply,transverse]

lemma Move.backed (h : Move X v w) (hx : ∀ x, X x = -1 * X (R T x)) :
    Move X (back T v) (back T w) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨fun t => -p (T-t),⟨(hp.1.comp (contDiff_const.sub contDiff_id)).neg,
    (hp.2.comp_homeomorph (Homeomorph.subLeft T)).neg⟩,?_⟩
  ext x
  simp only [back,Function.comp_apply,he,Pi.add_apply,Pi.mul_apply,transverse]
  rw [hx x]
  simp only [R]
  ring

lemma Lift.shifted (h : Lift d U X) (z : ℝ) : Lift d (shift U z) (shift X z) := by
  intro v w hv hw ho hm
  have hi := shift_orth ho (-z)
  have hk := hm.shifted (-z)
  rw [← shift_add,neg_add_cancel,shift_zero] at hi hk
  have ht := h _ _ (translate hv _) (translate hw _) hi hk
  have he : cellQ none U (shiftJet w (-z)) = cellQ none (shift U z) w := by
    rw [q_eq,q_eq]
    simp only [region,Measure.restrict_univ]
    rw [← (move_preserving (-z)).integral_comp (move_embedding _) (density (shift U z) w)]
    simp only [density,shiftJet,shift,move,neg_add_cancel_right]
  rwa [shift_mass,he] at ht

def defect (d : ℝ) (U : Field) (v w : Jet) : Field :=
  fun p => density U w p - d * v.1 p^2

lemma defect_int (hu : Matched U) (hv : CellForm none v) (hw : CellForm none w) :
    Integrable (defect d U v w) :=
  integrableOn_univ.mp ((hw.int_density hu).sub (hv.int_mass.const_mul d))

lemma defect_eq (hu : Matched U) (hv : CellForm none v) (hw : CellForm none w) :
    (∫ x in S, defect d U v w x) = Q S U w - d * sqMass S v.1 := by
  have hi : IntegrableOn (density U w) S := (hw.int_density hu).mono_set (subset_univ _)
  have hk : IntegrableOn (fun x => v.1 x^2) S := hv.int_mass.mono_set (subset_univ _)
  unfold defect
  rw [integral_sub hi (hk.const_mul _),integral_const_mul]
  rfl

lemma defect_back (he : ∀ p, U (R T p) = U p) (v w : Jet) (p : Pt) :
    defect d U v w (R T p) = defect d U (back T v) (back T w) p := by
  simp only [defect,back,Function.comp_apply,density,Pi.neg_apply,neg_sq,he]

lemma by_defect (hu : Matched U) (h : ∀ v w, CellForm none v → CellForm none w →
    Orth univ X v.1 → Move X v w → 0 ≤ ∫ x, defect d U v w x) : Lift d U X := by
  intro v w hv hw ho hm
  have hh := defect_eq (d:=d) (S:=univ) hu hv hw
  rw [Measure.restrict_univ] at hh
  exact sub_nonneg.mp (hh ▸ h _ _ hv hw ho hm)

end Tangential.LiftGap

