module
public import Proofs.Sections.Slices

/-! The four-dimensional integral is nonpositive, by applying the
one-variable comparison on the four coordinate slices. -/
@[expose] public noncomputable section
namespace Tangential.Sections
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {S : Set ℝ} {u : Field}

def two (u : Field) (i : Bool) : Four :=
  test u (dx (dx u)) true i + test u (dy (dy u)) false i

def four (u : Field) : Four := two u true + (two u false ∘ Prod.swap)

local instance : SFinite (vol S) := by unfold vol; infer_instance

namespace Profile
variable (hu : Profile S u)
include hu

lemma s_integral (i : Bool) :
    ∫ z, test u (dx (dx u)) true i z ∂vol₂ S ≤ 0 := by
  have ht := hu.int_test hu.x2 true i
  have h1 := int_B hu.u0 hu.x1 true
  have h2 := int_B hu.u0 hu.x2 true
  unfold vol₂ at ht h1 h2 ⊢
  rw [integral_prod_symm _ ht]
  apply integral_nonpos_of_ae
  filter_upwards [ae_box S,ht.prod_left_ae,h1.prod_left_ae,h2.prod_left_ae] with y hy ht h1 h2
  change (∫ x, test u (dx (dx u)) true i (x,y) ∂vol S) ≤ 0
  rw [prod_measure] at ht h1 h2 ⊢
  rw [integral_prod_symm _ ht]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,h1.prod_left_ae,h2.prod_left_ae]
    with z hz hz1 hz2
  exact hu.slice_s i hy hz hz1 hz2

lemma z_integral (i : Bool) :
    ∫ z, test u (dy (dy u)) false i z ∂vol₂ S ≤ 0 := by
  have ht := hu.int_test hu.y2 false i
  have h1 := int_B hu.u0 hu.y1 false
  have h2 := int_B hu.u0 hu.y2 false
  unfold vol₂ at ht h1 h2 ⊢
  rw [integral_prod_symm _ ht]
  apply integral_nonpos_of_ae
  filter_upwards [ae_box S,ht.prod_left_ae,h1.prod_left_ae,h2.prod_left_ae] with y hy ht h1 h2
  change (∫ x, test u (dy (dy u)) false i (x,y) ∂vol S) ≤ 0
  rw [prod_measure] at ht h1 h2 ⊢
  rw [integral_prod _ ht]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h1.prod_right_ae,h2.prod_right_ae]
    with s hs hs1 hs2
  exact hu.slice_z i hy hs hs1 hs2

lemma int_two (i : Bool) : Integrable (two u i) (vol₂ S) :=
  (hu.int_test hu.x2 true i).add (hu.int_test hu.y2 false i)

lemma two_integral (i : Bool) : ∫ z, two u i z ∂vol₂ S ≤ 0 := by
  simp only [two,Pi.add_apply]
  rw [integral_add (hu.int_test hu.x2 true i) (hu.int_test hu.y2 false i)]
  exact add_nonpos (hu.s_integral i) (hu.z_integral i)

lemma int_four : Integrable (four u) (vol₂ S) :=
  (hu.int_two true).add (hu.int_two false).swap

lemma four_integral : ∫ z, four u z ∂vol₂ S ≤ 0 := by
  simp only [four,Pi.add_apply]
  rw [integral_add (hu.int_two true) (hu.int_two false).swap]
  unfold vol₂
  simp only [Function.comp_apply]
  rw [integral_prod_swap]
  exact add_nonpos (hu.two_integral true) (hu.two_integral false)

end Profile
end Tangential.Sections

