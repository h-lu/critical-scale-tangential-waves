module
public import Proofs.Arc.Param
public import Proofs.Shear.Direction

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Data available before a tubular radius has been chosen. -/
structure Frame (g : Geometry) : Prop where
  opened : IsOpen g.Ω
  q : ContDiffOn ℝ ∞ g.q g.closed
  compact : IsCompact g.curve
  inside : g.curve ⊆ g.Ω
  shape : g.curve = range g.γ
  length : 0 < g.ell
  smooth : ContDiff ℝ ∞ g.γ
  periodic : Function.Periodic g.γ g.ell
  simple : ∀ t s, g.γ t = g.γ s ↔ SameAngle g.ell t s
  unit : ∀ t, mag (deriv g.γ t) = 1
  pos : ∀ t, 0 < g.κ t

variable {g : Geometry}
lemma _root_.Tangential.Geometry.Admissible.frame (h : g.Admissible) : Frame g :=
  ⟨h.isOpen,h.smooth_q,h.compact_curve,h.inside,h.curve_eq,h.length,h.smooth,h.periodic,
    h.simple,h.unit,h.pos⟩

lemma dot_left (x y : Pt) (c : ℝ) : dot2 (c • x) y = c * dot2 x y := by
  simp only [dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma dot_right (x y : Pt) (c : ℝ) : dot2 x (c • y) = c * dot2 x y := by
  simp only [dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma dot_symm (x y : Pt) : dot2 x y = dot2 y x := by unfold dot2;ring

namespace Frame
variable (b : Frame g)
include b

lemma curve (t : ℝ) : g.γ t ∈ g.curve := by rw [b.shape];exact mem_range_self _
lemma mem (t : ℝ) : g.γ t ∈ g.Ω := b.inside (b.curve t)
lemma zero (t : ℝ) : g.q (g.γ t) = 0 := (b.curve t).2

lemma q_at {x : Pt} (hx : x ∈ g.Ω) : ContDiffAt ℝ ∞ g.q x :=
  b.q.contDiffAt (mem_of_superset (b.opened.mem_nhds hx) subset_closure)

lemma normal_smooth : ContDiff ℝ ∞ g.normal := by
  have hd : ContDiff ℝ ∞ (grad g.q ∘ g.γ) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      (grad_smooth_at (b.q_at (b.mem t))).comp _ b.smooth.contDiffAt
  have hk : ContDiff ℝ ∞ g.κ :=
    ((hd.fst.mul hd.fst).add (hd.snd.mul hd.snd)).sqrt
      (fun t => (Real.sqrt_pos.mp (b.pos t)).ne')
  exact (hk.inv (fun t => (b.pos t).ne')).smul hd

lemma n_period : Function.Periodic g.normal g.ell := by
  intro y
  simp only [Geometry.normal,Geometry.κ,b.periodic y]

lemma n_unit (t : ℝ) : mag (g.normal t) = 1 := unit_scale _ (b.pos t)

lemma orthogonal (t : ℝ) : dot2 (g.normal t) (deriv g.γ t) = 0 := by
  have h := (b.q_at (b.mem t)).differentiableAt (by simp)
  have he := h.hasFDerivAt.comp_hasDerivAt t
    (b.smooth.differentiable (by simp) t).hasDerivAt
  rw [Wall.gradient_apply h] at he
  have hz : g.q ∘ g.γ = fun _ => 0 := funext b.zero
  rw [hz] at he
  rw [Geometry.normal,dot_left,← he.deriv,deriv_const',mul_zero]

lemma tube_smooth : ContDiff ℝ ∞ (fun p : Pt => g.tube p.1 p.2) :=
  (b.smooth.comp contDiff_fst).add (contDiff_snd.smul (b.normal_smooth.comp contDiff_fst))

lemma tube_period (r : ℝ) : Function.Periodic (fun t => g.tube t r) g.ell := by
  intro y
  simp only [Geometry.tube,b.periodic y,b.n_period y]

lemma normal_deriv (t : ℝ) : fderiv ℝ g.q (g.γ t) (g.normal t) = g.κ t := by
  rw [Wall.gradient_apply ((b.q_at (b.mem t)).differentiableAt (by simp)),Geometry.normal,
    dot_right,mag_dot]
  change (g.κ t)⁻¹ * (g.κ t)^2 = g.κ t
  have h := b.pos t
  field_simp

end Frame

end Tangential.Arc
