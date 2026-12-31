module
public import Proofs.Reflection.Projection

/-! The paired Sobolev form domain is closed under finite linear combinations. -/
@[expose] public noncomputable section
namespace Tangential.Reflection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Deformation Wall

variable {g : Geometry} {h : ℝ} {R : Field} {u v : Double}

lemma smul (hu : g.reflectedD h R u) (a : ℝ) : g.reflectedD h R (a • u) := by
  refine ⟨form_smul hu.1 a,form_smul hu.2.1 a,?_,?_⟩
  · filter_upwards [hu.2.2.1] with x hx
    change a * u.2.1 x = -(a * u.1.1 x)
    rw [hx,mul_neg]
  · filter_upwards [hu.2.2.2] with p hp
    change g.tubeField h (a • u.2.1) p = 2 * g.projected h R (a • u.1.1) p.1 *
      R p - g.tubeField h (a • u.1.1) p
    rw [tube_smul,tube_smul,projected_smul,hp]
    ring

lemma zero (g : Geometry) (h : ℝ) (R : Field) : g.reflectedD h R 0 := by
  have hz : HOne g.Ω 0 := by
    simpa only [zero_smul] using form_smul (represents (0 : graph g.Ω)).form 0
  refine ⟨hz,hz,Eventually.of_forall fun x => (neg_zero : -(0:ℝ) = 0).symm,?_⟩
  apply Eventually.of_forall
  intro p
  change (0:ℝ) = 2 * g.projected h R 0 p.1 * R p - 0
  have he := projected_smul g h R 0 0 p.1
  rw [zero_smul,zero_mul] at he
  rw [he,mul_zero,zero_mul,sub_zero]

namespace Setup
variable (b : Setup g h R)
include b

lemma add (hu : g.reflectedD h R u) (hv : g.reflectedD h R v) :
    g.reflectedD h R (u+v) := by
  refine ⟨form_add hu.1 hv.1,form_add hu.2.1 hv.2.1,?_,?_⟩
  · filter_upwards [hu.2.2.1,hv.2.2.1] with x hx hy
    change u.2.1 x + v.2.1 x = -(u.1.1 x + v.1.1 x)
    rw [hx,hy,neg_add]
  · filter_upwards [hu.2.2.2,hv.2.2.2,b.add_ae hu.1.2.1 hv.1.2.1] with p hp hq he
    change g.tubeField h (u.2.1+v.2.1) p = 2 * g.projected h R (u.1.1+v.1.1) p.1 *
      R p - g.tubeField h (u.1.1+v.1.1) p
    rw [tube_add,tube_add,he,hp,hq]
    ring

lemma sum {ι : Type*} (S : Finset ι) (f : ι → Double)
    (hf : ∀ i ∈ S, g.reflectedD h R (f i)) :
    g.reflectedD h R (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _ _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact b.add (hf _ (Finset.mem_insert_self ..)) (ih fun _ j => hf _ (Finset.mem_insert_of_mem j))

end Setup

end Tangential.Reflection
