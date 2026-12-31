module
public import Proofs.PhaseReference.Cut
public import Proofs.PhaseReference.Physical

/-! Evaluation at zero action in the interior of the outer cutoff. -/
@[expose] public noncomputable section
namespace Tangential.PhaseReference
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseBound PhaseWindow PhaseMetric TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t y s r : ℝ} {x z : Pt} {u v : Field} {f : Profile} {n : ℕ}

lemma drift_zero (hf : DifferentiableAt ℝ f (point x)) (t : ℝ) (K : Speed) :
    drift t K f (point x) = t * dx (sectionAt f) x := by
  have hd : HasDerivAt (fun r => point (r,x.2)) along x.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
  have he : dx (sectionAt f) x = fderiv ℝ f (point x) along :=
    (hf.hasFDerivAt.comp_hasDerivAt _ hd).deriv
  rw [he,← smul_eq_mul,← map_smul]
  simp [drift,point,rot,along]
  rfl

variable (d : Built g c A I)

lemma metric (hx : |√t*x.2| < 1) :
    d.approx.metric g t (point x) = factor g t x := by
  simp only [Approximation.metric,Built.approx,point,d.outer.2.1 _ hx.le,
    factor,one_mul,mul_one]

lemma state (hx : |√t*x.2| < 1) :
    d.approx.extendedB g c A t (point x) = g.Bh A t (chart g t x) := by
  simp only [Approximation.extendedB,Built.approx,point,d.outer.2.1 _ hx.le,d.geo.path_one,
    Geometry.B₀,chart,one_mul]
  ring

lemma interior (hx : |√t*x.2| < 1) :
    ∀ᶠ y in 𝓝 x, |√t*y.2| < 1 :=
  (show ContinuousAt (fun y : Pt => |√t*y.2|) x by fun_prop).eventually (gt_mem_nhds hx)

lemma normal_eq (hx : |√t*x.2| < 1) :
    ds (d.approx.metric g * ds (cut d)) t (point x) =
      dy (factor g t * dy (d.sheet t)) x := by
  have he : sectionAt (d.approx.metric g t * ds (cut d) t) =ᶠ[𝓝 x]
      factor g t * dy (d.sheet t) := by
    filter_upwards [interior hx] with y hy
    exact congrArg (· * dy (d.sheet t) y) (metric d hy)
  exact (TubeLap.dy_congr he).eq_of_nhds

def Regular (t : ℝ) :=
  ∀ x : Pt, DifferentiableAt ℝ (cut d t) (point x) ∧
    DifferentiableAt ℝ (conjugate d t) (point x)

lemma regular : ∀ᶠ t in 𝓝[>] (0:ℝ), Regular d t := by
  filter_upwards [(truncate d 0).left.reg,(momentum d 0).left.reg] with t hu hv x
  exact ⟨(hu _ (center d x)).differentiableAt (by simp),
    (hv _ (center d x)).differentiableAt (by simp)⟩

lemma tangent_eq (ht : Regular d t) (hx : |√t*x.2| < 1) :
    PhaseWindow.move d.K (conjugate d) t (point x) =
      t * dx (transport g t (d.sheet t)) x := by
  have he : sectionAt (conjugate d t) =ᶠ[𝓝 x] transport g t (d.sheet t) := by
    filter_upwards [interior hx] with y hy
    change (d.approx.metric g t (point y))⁻¹ * drift t (d.K t) (cut d t) (point y) =
      (factor g t y)⁻¹ * (t*dx (d.sheet t) y)
    rw [metric d hy,drift_zero (ht y).1]
    rfl
  exact (drift_zero (ht x).2 _ _).trans (congrArg (t * ·) (TubeLap.dx_congr he).eq_of_nhds)

end Tangential.PhaseReference
