module
public import Proofs.PowerForm.Domain

/-! The mass form is definite since the representatives are smooth on the entire plane. -/
@[expose] public noncomputable section
namespace Tangential.PowerForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest PowerSpace
open scoped RealInnerProductSpace

variable {c : Cells} {W V f g R : Field} {ρ k a b : ℝ} {p q : Line}

lemma form (u : D) : CellForm none (jet u) := by
  obtain ⟨K,hK,h⟩ := bounded u
  obtain ⟨p,hp,he⟩ := Wall.cut_exists isOpen_univ hK (subset_univ _)
  have hh : transverse p * (u : Field) = (u : Field) := by
    ext ⟨s,z⟩
    by_cases hz : z ∈ K
    · rw [Pi.mul_apply,transverse,(he _ hz).self_of_nhds,one_mul]
    rw [Pi.mul_apply,h s z hz,mul_zero]
  exact hh ▸ (Transverse.regular_good (good u)).cut (p:=p) ⟨hp.smooth,hp.compact⟩

lemma local_form (u : D) : localForm (jet u) :=
  fun _ _ => EvenGap.restrict_test isOpen_univ
    (isOpen_lt continuous_snd.abs continuous_const) (subset_univ _)
    ⟨(form u).1,(form u).2.1⟩

def mass : Form D where
  toFun u :=
    { toFun := fun v => MovingTest.pair u v
      map_add' := by
        intro v w
        change (∫ x, u.val x * (v.val x + w.val x)) = _
        simp_rw [mul_add]
        exact integral_add ((l2 u).integrable_mul (l2 v)) ((l2 u).integrable_mul (l2 w))
      map_smul' := by
        intro t v
        change (∫ x, u.val x * (t * v.val x)) = t * ∫ x, u.val x * v.val x
        simp_rw [mul_left_comm _ t,integral_const_mul] }
  map_add' u v := by
    ext w
    change (∫ x, (u.val x + v.val x) * w.val x) = _
    simp_rw [add_mul]
    exact integral_add ((l2 u).integrable_mul (l2 w)) ((l2 v).integrable_mul (l2 w))
  map_smul' t u := by
    ext w
    change (∫ x, t * u.val x * w.val x) = t * ∫ x, u.val x * w.val x
    simp_rw [mul_assoc,integral_const_mul]

lemma mass_apply (u v : D) : mass u v = ∫ x, u.val x * v.val x := rfl

lemma mass_diag (u : D) : mass u u = sqMass univ u := by
  simp only [mass_apply,sqMass,Measure.restrict_univ,sq]

lemma mass_metric : PowerSpace.Metric mass := by
  refine ⟨fun u v => ?_,fun u => ?_,fun u h => ?_⟩
  · simp only [mass_apply,mul_comm]
  · rw [mass_diag]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [mass_diag] at h
  exact Subtype.ext ((form u).eq_zero_of_mass (smooth u).continuous h)

lemma mass_norm (u : D) : PowerSpace.length mass u = l2Norm univ u := by
  rw [PowerSpace.length,mass_diag,l2Norm]

end Tangential.PowerForm
