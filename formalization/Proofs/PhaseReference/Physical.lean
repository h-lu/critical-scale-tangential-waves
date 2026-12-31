module
public import Proofs.PhaseReference.Lift

/-! Divergence form in the scaled tube and vanishing of the residual off the support. -/
@[expose] public noncomputable section
namespace Tangential.PhaseReference
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseBound PhaseWindow PhaseMetric TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t y s r : ℝ} {x z : Pt} {u v : Field} {f : Profile} {n : ℕ}

def transport (g : Geometry) (t : ℝ) (u : Field) : Field :=
  fun x => (factor g t x)⁻¹ * (t * dx u x)

lemma normal (hg : g.Admissible) (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Pt) :
    dy (factor g t * dy u) x =
      g.curvature x.1*t * dy u x + factor g t x * dy (dy u) x := by
  have hd : dy (factor g t) x = g.curvature x.1*t := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' x.2).const_mul (g.curvature x.1*t)).const_add 1).deriv
  rw [dy_mul ((factor_smooth hg t).differentiable (by simp))
    (diff_dy (hu.of_le (by simp))),Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hd]

lemma tangential (hg : g.Admissible) (hu : ContDiff ℝ ∞ u) (hx : x ∈ cover g t) :
    dx (transport g t u) x = (t*dx (dx u) x * factor g t x -
      t*dx u x * dx (factor g t) x) / factor g t x ^ 2 := by
  have hd := (slice_x (diff_dx (hu.of_le (by simp))) x).const_mul t
  have ha := slice_x ((factor_smooth hg t).differentiable (by simp)) x
  simpa only [transport,dx,div_eq_inv_mul] using!
    (hd.div ha (factor_pos hg hx).ne').deriv

lemma physical (hg : g.Admissible) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hx : x ∈ cover g t) (he : ∀ q ∈ cover g t, v (chart g t q) = u q) (A : ℝ → Field) :
    g.residual A t v (chart g t x) =
      (factor g t x)⁻¹ * (factor g t x *
        (2*(g.Bh A t (chart g t x) * u x) - u x * u x) -
          dy (factor g t * dy u) x - t * dx (transport g t u) x) := by
  have h := TubeLap.read hg hx hv he (0 : Field)
  have ha := (factor_pos hg hx).ne'
  simp only [TubeLap.D,TubeLap.drift,TubeLap.op,Pi.zero_apply,mul_zero,zero_mul,add_zero] at h
  rw [Geometry.residual,he _ hx,(eq_div_iff (pow_ne_zero 2 ha)).mpr
    ((mul_comm _ _).trans h.symm),
    normal hg hu,tangential hg hu hx]
  field_simp
  ring

lemma zero_residual (he : u =ᶠ[𝓝 x] fun _ => 0) :
    g.residual A t u x = 0 := by
  rw [Geometry.residual,lap,Pi.add_apply,he.eq_of_nhds,
    (TubeLap.dx_congr (TubeLap.dx_congr he)).eq_of_nhds,
    (TubeLap.dy_congr (TubeLap.dy_congr he)).eq_of_nhds]
  simp [dx,dy]

end Tangential.PhaseReference
