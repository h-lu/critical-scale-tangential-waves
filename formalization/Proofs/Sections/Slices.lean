module
public import Proofs.Sections.Product

/-! Implement the one-variable test for each side of each ordered pair.
The crest and the finite trough can be either Dirichlet or Neumann. -/
public noncomputable section
namespace Tangential.Sections
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {S : Set ℝ} {u : Field} {x a : ℝ}

lemma side (i : Bool) (h : x ≠ a) :
    ∀ᶠ t in 𝓝 x, precedes i t a ↔ precedes i x a := by
  rcases h.lt_or_gt with h|h
  · filter_upwards [gt_mem_nhds h] with t ht
    cases i <;> simp [precedes,h,h.not_gt,mem_Iio.mp ht,(mem_Iio.mp ht).not_gt]
  filter_upwards [lt_mem_nhds h] with t ht
  cases i <;> simp [precedes,h,h.not_gt,mem_Ioi.mp ht,(mem_Ioi.mp ht).not_gt]

lemma locally_constant {J : Set ℝ} (h : ∀ᶠ t in 𝓝 x, t ∈ J ↔ x ∈ J) :
    J ∈ 𝓝 x ∨ Jᶜ ∈ 𝓝 x := by
  by_cases hx : x ∈ J
  · exact .inl (h.mono (fun _ ht => ht.mpr hx))
  exact .inr (h.mono (fun _ ht h' => hx (ht.mp h')))

namespace Profile
variable (hu : Profile S u)
include hu

lemma slice_s (i : Bool) {y : Pt} (hy : y ∈ box S) {z : ℝ} (hz : z ∈ interior S)
    (hi : IntegrableOn (fun s => B u (dx u) true ((s,z),y)) (Ioi 0))
    (hi' : IntegrableOn (fun s => B u (dx (dx u)) true ((s,z),y)) (Ioi 0)) :
    ∫ s in Ioi (0:ℝ), test u (dx (dx u)) true i ((s,z),y) ≤ 0 := by
  let p := fun (v : Field) (s : ℝ) => v (s,z)*u y
  let q := fun (v : Field) (s : ℝ) => v (s,y.2)*u (y.1,z)
  let J : Set ℝ := {s | ((s,z),y) ∈ ordered i}
  have hx := (dx_smooth hu.axial.smooth).differentiable (by simp)
  have hd (v : Field) (hv : Differentiable ℝ v) (s : ℝ) :
      HasDerivAt (p v) (p (dx v) s) s ∧ HasDerivAt (q v) (q (dx v) s) s :=
    ⟨(slice_x hv (s,z)).mul_const _,(slice_x hv (s,y.2)).mul_const _⟩
  have hc := hu.x2.cont
  rw [← interior_Ici]
  refine wronskian (S := Ici 0) (J := J) (p := p u) (q := q u)
    (p' := p (dx u)) (q' := q (dx u)) (p'' := p (dx (dx u))) (q'' := q (dx (dx u)))
    (.inl rfl) (fun s => (hd u hu.axial.diff s).1)
    (fun s => (hd u hu.axial.diff s).2) (fun s => (hd _ hx s).1) (fun s => (hd _ hx s).2)
    ((hc.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
    ((hc.comp (continuous_id.prodMk continuous_const)).mul continuous_const) ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs h
    rw [interior_Ici] at h
    have he := (mem_Ici.mp hs).eq_or_lt.resolve_right h
    simp [p,q,← he,hu.axial.axis]
  · intro s _ he
    have h : s ≠ y.1 := by rintro rfl; exact he (mul_comm _ _)
    exact locally_constant ((side i h).mono fun _ ht => and_congr_left' ht)
  · intro s hs
    exact ⟨mul_nonneg (hu.nonneg s hs _ (interior_subset hz)) (hu.pos y hy).le,
      mul_nonneg (hu.nonneg s hs _ (interior_subset hy.2)) (hu.pos (y.1,z) ⟨hy.1,hz⟩).le⟩
  · rw [interior_Ici]
    exact fun s hs => mul_pos (hu.pos (s,y.2) ⟨hs,hy.2⟩) (hu.pos (y.1,z) ⟨hy.1,hz⟩)
  · rw [interior_Ici]; exact hi
  · rw [interior_Ici]; exact hi'

lemma slice_z (i : Bool) {y : Pt} (hy : y ∈ box S) {s : ℝ} (hs : 0 < s)
    (hi : IntegrableOn (fun z => B u (dy u) false ((s,z),y)) (interior S))
    (hi' : IntegrableOn (fun z => B u (dy (dy u)) false ((s,z),y)) (interior S)) :
    ∫ z in interior S, test u (dy (dy u)) false i ((s,z),y) ≤ 0 := by
  let p := fun (v : Field) (z : ℝ) => v (s,z)*u y
  let q := fun (v : Field) (z : ℝ) => u (s,y.2)*v (y.1,z)
  let J : Set ℝ := {z | ((s,z),y) ∈ ordered i}
  have hd (v : Field) (hv : Differentiable ℝ v) (z : ℝ) :
      HasDerivAt (p v) (p (dy v) z) z ∧ HasDerivAt (q v) (q (dy v) z) z :=
    ⟨(slice_y hv (s,z)).mul_const _,(slice_y hv (y.1,z)).const_mul _⟩
  have hc := hu.y2.cont
  refine wronskian (J := J) (p := p u) (q := q u)
    (p' := p (dy u)) (q' := q (dy u)) (p'' := p (dy (dy u))) (q'' := q (dy (dy u)))
    hu.span (fun z => (hd u hu.axial.diff z).1)
    (fun z => (hd u hu.axial.diff z).2) (fun z => (hd _ hu.axial.dy.diff z).1)
    (fun z => (hd _ hu.axial.dy.diff z).2)
    ((hc.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
    (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))) ?_ ?_ ?_ ?_ hi hi'
  · intro z hz he
    rcases hu.ends z hz he with h|h <;> simp [p,q,h]
  · intro z _ he
    have h : z ≠ y.2 := by rintro rfl; exact he rfl
    exact locally_constant ((side i h).mono fun _ ht => and_congr_right' ht)
  · intro z hz
    exact ⟨mul_nonneg (hu.nonneg s hs.le z hz) (hu.pos y hy).le,
      mul_nonneg (hu.pos (s,y.2) ⟨hs,hy.2⟩).le (hu.nonneg y.1 (mem_Ioi.mp hy.1).le z hz)⟩
  · exact fun z hz => mul_pos (hu.pos (s,y.2) ⟨hs,hy.2⟩) (hu.pos (y.1,z) ⟨hy.1,hz⟩)

end Profile
end Tangential.Sections

