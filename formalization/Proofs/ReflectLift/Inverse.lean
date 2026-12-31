module
public import Proofs.ReflectLift.Band

/-! Local inversion of the scaled tube chart for smooth descent to the physical plane. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall Deformation

variable {g : Geometry} {h : ℝ} {p : Pt}

lemma inverse_chart (b : Tube g h) (hp : p ∈ cover g h) :
    ∃ G : Pt → Pt, ContDiffAt ℝ ∞ G (chart g h p) ∧ G (chart g h p) = p ∧
      ∀ᶠ x in 𝓝 (chart g h p), G x ∈ cover g h ∧ chart g h (G x) = x := by
  have hm := matrix_injective b.geo b.pos (factor_pos b.geo hp)
  have ho := (LinearMap.injective_iff_surjective (f:=(matrix g h p).toLinearMap)).mp hm
  let L := ContinuousLinearEquiv.ofBijective (matrix g h p)
    (LinearMap.ker_eq_bot.mpr hm) (LinearMap.range_eq_top.mpr ho)
  have hd : HasFDerivAt (chart g h) L.toContinuousLinearMap p := chart_deriv b.geo h p
  have hr : ContDiffAt ℝ ∞ (chart g h) p := (chart_smooth b.geo h).contDiffAt
  let e := hr.toOpenPartialHomeomorph (chart g h) hd (by simp)
  have he : ⇑e = chart g h := hr.toOpenPartialHomeomorph_coe hd (by simp)
  have hs : p ∈ e.source := hr.mem_toOpenPartialHomeomorph_source hd (by simp)
  have ht : chart g h p ∈ e.target := by rw [← he]; exact e.map_source hs
  have hl : e.symm (chart g h p) = p := by rw [← he]; exact e.left_inv hs
  have hc : ContDiffAt ℝ ∞ e.symm (chart g h p) :=
    e.contDiffAt_symm (f₀':=L) ht (by rw [he,hl];exact hd) (by rw [he,hl];exact hr)
  refine ⟨e.symm,hc,hl,?_⟩
  have ha := hc.continuousAt (cover_open.mem_nhds (hl.symm ▸ hp))
  filter_upwards [ha,e.open_target.mem_nhds ht] with x hx hy
  exact ⟨hx,by rw [← he];exact e.right_inv hy⟩

lemma descend {F : Field} {n : ℕ∞} (b : Tube g h) (hp : p ∈ cover g h)
    (hd : ContDiffAt ℝ n (F ∘ chart g h) p) : ContDiffAt ℝ n F (chart g h p) := by
  obtain ⟨G,hG,hp',he⟩ := inverse_chart b hp
  have hi : ContDiffAt ℝ n (F ∘ chart g h) (G (chart g h p)) := hp'.symm ▸ hd
  apply (hi.comp _ (hG.of_le (by simp))).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  simp only [Function.comp_apply,hx.2]

end Tangential.ReflectLift
