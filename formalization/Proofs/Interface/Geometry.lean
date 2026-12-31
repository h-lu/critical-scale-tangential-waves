module
public import Proofs.TwistsFull
public import Waves.Results

/-! Basic consequences of the reviewed admissibility hypothesis.
All derivatives of the crossing function used along the interface
are ordinary interior derivatives. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology
variable {g : Geometry} {x : Pt} {f : Field}

lemma grad_smooth_at (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (grad f) x := by
  have hd := h.fderiv_right (m:=∞) (by simp)
  have h' := (hd.clm_apply (contDiffAt_const (c:=((1,0):Pt)))).prodMk
    (hd.clm_apply (contDiffAt_const (c:=((0,1):Pt))))
  apply h'.congr_of_eventuallyEq
  filter_upwards [(h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with p hp
  exact Prod.ext (dx_eq (hp.differentiableAt (by simp))) (dy_eq (hp.differentiableAt (by simp)))

namespace Geometry.Admissible
variable (h : g.Admissible)
include h

lemma isOpen : IsOpen g.Ω := h.1
lemma connected : IsConnected g.Ω := h.2.1
lemma bounded : Bornology.IsBounded g.Ω := h.2.2.1
lemma compact : IsCompact g.closed := h.bounded.isCompact_closure
lemma boundary (x) (hx : x ∈ frontier g.Ω) : ∃ f, Defines g.Ω x f := h.2.2.2.1 x hx
lemma smooth_p : ContDiffOn ℝ ∞ g.p g.closed := h.2.2.2.2.1
lemma smooth_q : ContDiffOn ℝ ∞ g.q g.closed := h.2.2.2.2.2.1
lemma compact_curve : IsCompact g.curve := h.2.2.2.2.2.2.1
lemma inside : g.curve ⊆ g.Ω := h.2.2.2.2.2.2.2.1
lemma curve_eq : g.curve = range g.γ := h.2.2.2.2.2.2.2.2.1
lemma length : 0 < g.ell := h.2.2.2.2.2.2.2.2.2.1
lemma smooth : ContDiff ℝ ∞ g.γ := h.2.2.2.2.2.2.2.2.2.2.1
lemma periodic : Function.Periodic g.γ g.ell := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma simple (s t) : g.γ s = g.γ t ↔ SameAngle g.ell s t :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 s t
lemma unit (y) : mag (deriv g.γ y) = 1 := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y).1
lemma pos (y) : 0 < g.κ y := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y).2
lemma tubular : g.Tubular := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma gamma (y) : g.γ y ∈ g.curve := by rw [h.curve_eq]; exact mem_range_self _
lemma mem (y) : g.γ y ∈ g.Ω := h.inside (h.gamma y)
lemma vanishes (y) : g.q (g.γ y) = 0 := (h.gamma y).2

lemma grad (y : ℝ) : ContDiffAt ℝ ∞ (Tangential.grad g.q) (g.γ y) :=
  grad_smooth_at (h.smooth_q.contDiffAt
    (mem_of_superset (h.isOpen.mem_nhds (h.mem y)) subset_closure))

lemma kappa : ContDiff ℝ ∞ g.κ := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hg := (h.grad y).comp y h.smooth.contDiffAt
  have hd := (hg.fst.mul hg.fst).add (hg.snd.mul hg.snd)
  exact hd.sqrt (Real.sqrt_pos.mp (h.pos y)).ne'

lemma k_period : Function.Periodic g.κ g.ell :=
  h.periodic.comp (mag ∘ Tangential.grad g.q)

lemma k_range : IsCompact (range g.κ) := by
  rw [← h.k_period.image_Icc h.length 0]
  exact isCompact_Icc.image h.kappa.continuous

lemma k_min : ∃ y, ∀ t, g.κ y ≤ g.κ t := by
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := h.k_range.exists_isMinOn (range_nonempty _) continuousOn_id
  exact ⟨y,fun t => hy (mem_range_self t)⟩

lemma k_max : ∃ y, ∀ t, g.κ t ≤ g.κ y := by
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := h.k_range.exists_isMaxOn (range_nonempty _) continuousOn_id
  exact ⟨y,fun t => hy (mem_range_self t)⟩

end Geometry.Admissible
end Tangential
