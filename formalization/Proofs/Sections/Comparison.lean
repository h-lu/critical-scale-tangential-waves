module
public import Proofs.Sections.Integral

/-! The two-section inequality. All four derivatives have now been
integrated, and the strict cross difference of the coefficient determines
the sign of the determinant. -/
@[expose] public noncomputable section
namespace Tangential.Sections
open Set MeasureTheory Filter
open scoped Topology
variable {S : Set ℝ} {u C : Field}

def delta (C : Field) (z : Quad) : ℝ :=
  C (z.1.1,z.2.2) + C (z.2.1,z.1.2) - C z.1 - C z.2

lemma mask_swap (u : Field) (z : Quad) : mask u false z.swap = mask u true z := by
  have h : z.swap ∈ ordered false ↔ z ∈ ordered true := by simp [ordered,precedes]
  have hp : P u u z.swap = P u u z := mul_comm _ _
  have hq : Q u u z.swap = Q u u z := mul_comm _ _
  rw [mask,mask]
  by_cases hz : z ∈ ordered true
  · rw [indicator_of_mem (h.mpr hz),indicator_of_mem hz,hp,hq]
  rw [indicator_of_notMem (mt h.mp hz),indicator_of_notMem hz]

lemma four_eq (he : ∀ x, lap u x = C x*u x) (z : Quad) :
    four u z = mask u true z * P u u z * Q u u z * delta C z := by
  simp only [four,two,test,Pi.add_apply,Pi.mul_apply,Function.comp_apply,mask_swap]
  obtain ⟨⟨s,z⟩,⟨t,w⟩⟩ := z
  have h (x : Pt) : dy (dy u) x = C x*u x - dx (dx u) x := by
    rw [← he,lap,Pi.add_apply]; ring
  simp only [B,P,Q,Prod.swap_prod_mk,Bool.false_eq_true,↓reduceIte,h,delta]
  ring

lemma Profile.PQ_pos (hu : Profile S u) {z : Quad} (hz : z ∈ box S ×ˢ box S) :
    0 < P u u z ∧ 0 < Q u u z :=
  ⟨mul_pos (hu.pos _ hz.1) (hu.pos _ hz.2),
    mul_pos (hu.pos (z.1.1,z.2.2) ⟨hz.1.1,hz.2.2⟩)
      (hu.pos (z.2.1,z.1.2) ⟨hz.2.1,hz.1.2⟩)⟩

theorem Profile.compare (hu : Profile S u) (he : ∀ x, lap u x = C x*u x)
    (hC : ∀ z ∈ box S ×ˢ box S, z ∈ ordered true → 0 < delta C z) :
    ∀ z ∈ box S ×ˢ box S, z ∈ ordered true → Q u u z ≤ P u u z := by
  have h0 : 0 ≤ᵐ[vol₂ S] four u := by
    filter_upwards [ae_quad S] with z hz
    obtain ⟨hp,hq⟩ := hu.PQ_pos hz
    rw [four_eq he,Pi.zero_apply,mask]
    by_cases ho : z ∈ ordered true
    · rw [indicator_of_mem ho]
      exact mul_nonneg (mul_nonneg (mul_nonneg (weight_nonneg _ _) hp.le) hq.le) (hC z hz ho).le
    simp [ho]
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hu.int_four).mp
    (le_antisymm hu.four_integral (integral_nonneg_of_ae h0))
  rw [quad_measure] at hz
  let A := (box S ×ˢ box S) ∩ ordered true
  have ha : IsOpen A := (open_box.prod open_box).inter (open_ordered _)
  have hh : (fun z => max (Q u u z) (P u u z)) =ᵐ[volume.restrict A] P u u := by
    filter_upwards [ae_restrict_mem ha.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (show A ⊆ box S ×ˢ box S from inter_subset_left) hz]
      with z hz hz'
    apply max_eq_right
    by_contra! ht
    obtain ⟨hp,hq⟩ := hu.PQ_pos hz.1
    rw [four_eq he,mask,indicator_of_mem hz.2,Pi.zero_apply] at hz'
    exact (mul_pos (mul_pos (mul_pos (weight_pos hq ht) hp) hq) (hC _ hz.1 hz.2)).ne' hz'
  have hp := cont_P hu.u0.cont hu.u0.cont
  have hq := cont_Q hu.u0.cont hu.u0.cont
  have ha' := Measure.eqOn_of_ae_eq hh (hq.max hp).continuousOn hp.continuousOn
    (by rw [ha.interior_eq]; exact subset_closure)
  exact fun z hz h => max_eq_right_iff.mp (ha' ⟨hz,h⟩)

end Tangential.Sections

