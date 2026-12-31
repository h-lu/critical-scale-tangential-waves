module
public import Proofs.Counts.Mode

/-! Exact coercivity of the lifted upper line. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

lemma directions_zero {E : Type} [AddCommGroup E] [Module ℝ E] (P : E → Prop) :
    Directions ℝ P 0 := by
  refine ⟨0,fun a ha => (ha ?_).elim⟩
  ext i; exact Fin.elim0 i

lemma count_zero {E : Type} [AddCommGroup E] [Module ℝ E] {P : E → Prop}
    (hp : ∀ v, ¬ P v) : Count ℝ P 0 := by
  refine ⟨directions_zero P,?_⟩
  rintro ⟨b,hb⟩
  exact hp _ (hb 1 one_ne_zero)

lemma CellForm.allowed {t : Option ℝ} {v : Jet} (h : CellForm t v) (V : Line) :
    Allowed t (liftLine V) := by
  cases t with
  | none => trivial
  | some T => exact ⟨h.pair.1.val.1,rfl⟩

lemma LineMode.lift_reg {V f : Line} {a : ℝ} (h : LineMode V a f) (hV : Confines V)
    (hm : MatchedLine V) {t : Option ℝ} (ha : Allowed t (liftLine f)) :
    Ground.Regular t (liftLine f) := by
  have hy : BoundedField (0 : Field) := bounded_const 0
  refine ⟨contDiff_line h.1,ha,?_,?_,?_,?_⟩
  · rw [dx_line]; exact (h.first_decay hV hm).bounded
  · rw [dy_line]; exact hy
  · rw [dx_line,dx_line]; exact (h.second_decay hV hm).bounded
  · rw [dy_line,dy_zero]; exact hy

namespace Cells.Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma upper_mode : LineMode c.upper (c.μ^2) c.φplus ∧
    (∫ s, c.φplus s ^ 2) = 1 ∧ ∀ s, 0 < c.φplus s := by
  obtain ⟨l,e,_,_,he,_,hf,hp,h,_⟩ := hc.upper_spectrum
  rw [← hf] at hp
  rw [← he,← hf]; exact ⟨(h 1 le_rfl).1,(h 1 le_rfl).2,hp⟩

lemma lower_mode : LineMode c.lower (-c.a) c.φ ∧
    (∫ s, c.φ s ^ 2) = 1 ∧ ∀ s, 0 < c.φ s := by
  obtain ⟨l,e,_,_,he,_,hf,hp,h,_⟩ := hc.lower_spectrum
  rw [← hf] at hp
  rw [← he,← hf]; exact ⟨(h 1 le_rfl).1,(h 1 le_rfl).2,hp⟩

theorem upper_gap {t : Option ℝ} {v : Jet} (hv : CellForm t v) :
    c.μ^2 * cellMass t v ≤ cellQ t (liftLine c.upper) v := by
  have hh := hc.upper_mode
  refine Ground.inequality hv hc.1.lift (hh.1.lift_reg hc.isUpper.confines hc.1 (hv.allowed _))
    (Eventually.of_forall fun x => Or.inr (hh.2.2 x.1)) (B := 0) (fun x => ?_) ?_
  · simpa [liftLine] using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hc.isUpper.pos x.1).le
  intro x _
  rw [lap_line]
  exact (hh.1.2.2.2 x.1).ge

lemma upper_index (t : Option ℝ) : Count ℝ (Negative t (liftLine c.upper)) 0 := by
  apply count_zero
  rintro v ⟨hv,hm,hq⟩
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_right (sq_nonneg _) hm.le).trans (hc.upper_gap hv))) hq

end Cells.Lines

end Tangential

