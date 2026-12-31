module
public import Proofs.Transverse.Equation

/-! The normalized confining potential on the full form domain. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

variable {c : Cells} {W V f : Field} {v : Jet} {S : Set Pt}

def E (V : Field) (v : Jet) : Field := fun x =>
  v.2.1 x ^ 2 + v.2.2 x ^ 2 + V x * v.1 x ^ 2

lemma potential_linear (hc : c.Lines) (hm : Matched (c.U W)) :
    ∃ B, ∀ x, |potential c W x / 2| ≤ |x.1|+B := by
  obtain ⟨B,hB⟩ := hm.growth
  have hr : c.unitScale ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr hc.v₀_gt.le)
  have hp := hc.unitScale_pos
  refine ⟨B,fun x => ?_⟩
  rw [WholeGap.potential_value hc W,show ∀ y : ℝ, c.unitScale^2 * (2*y)/2 = c.unitScale^2*y
    from fun _ => by ring,abs_mul,abs_of_pos (sq_pos_of_pos hp)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.le hr)).trans ((hB _).trans ?_)
  simp only [WholeGap.scale,abs_mul,abs_of_pos hp]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hr) _

lemma energy_int (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : Confined S v) :
    IntegrableOn (E (potential c W) v) S := by
  have h := potential_moderate hc hw
  obtain ⟨B,hB⟩ := potential_linear hc ((hc.matched_iff _).mpr (.inr hw))
  have hi := hv.int_potential (U:=fun x => potential c W x / 2)
    (((h 0).1 ()).continuous.div_const 2) hB
  have he : IntegrableOn (fun x => potential c W x * v.1 x ^ 2) S := by
    rw [show (fun x => potential c W x * v.1 x ^ 2) =
      (fun x => 2 * (potential c W x / 2 * v.1 x ^ 2)) by ext; ring]
    exact hi.const_mul 2
  exact (hv.1.2.1.integrable_sq.add hv.1.2.2.integrable_sq).add he

lemma form_E (S : Set Pt) (V : Field) (v : Jet) :
    form S 1 V v = ∫ x in S, E V v x := by
  simp only [form,E,one_mul]

lemma plane_E (c : Cells) (W : Field) (v : Jet) :
    frozenQ c W v = ∫ x, E (potential c W) v x := by
  rw [frozenQ,form_E,Measure.restrict_univ]

lemma plane_int (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellForm none v) :
    Integrable (E (potential c W) v) := by
  simpa only [region,integrableOn_univ] using energy_int hc hw hv.2.1

end Tangential.Transverse

