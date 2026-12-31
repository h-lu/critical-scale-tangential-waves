module
public import Proofs.ModePeak.Metric

/-! The fast equation on a fixed smooth extension of the tube, with arbitrary scalar normalization. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

open Wall
variable (P : Layer.Patch g) {σ : ℝ}

def view (P : Layer.Patch g) (h σ : ℝ) (f : Field) : Field :=
  σ • fast h (g.tubeField h (P.φ*f))

lemma view_smooth (hf : ContDiffOn ℝ ∞ f g.closed) (h σ : ℝ) :
    ContDiff ℝ ∞ (view P h σ f) :=
  (ModeBounds.smooth (((P.mul_smooth hf).smooth).comp (chart_smooth P.geo h)) h).const_smul σ

lemma germ (hp : p ∈ cover g h) (f : Field) :
    P.φ*f =ᶠ[𝓝 (chart g h p)] f := by
  have ht : g.distCurve (chart g h p) < g.r₀ := maps P.geo hp
  exact P.identity f (P.band ⟨subset_closure (zone_subset P.geo (maps P.geo hp)),ht.le⟩)

lemma view_eq (hz : point h z ∈ cover g h) (σ : ℝ) (f : Field) :
    view P h σ f z = σ * g.tubeField h f (point h z) := by
  exact congrArg (σ * ·) (germ P hz f).eq_of_nhds

def Principal (g : Geometry) (h : ℝ) (p z : Pt) (F : Field) :=
  dy (dy F) z - (h*TubeLap.drift g h p)*dy F z + factor g h p ^ 2 * dx (dx F) z +
    (factor g h p*h*g.curvature p.1)*dx F z

lemma equation (hf : ContDiffOn ℝ ∞ f g.closed) (hz : point h z ∈ cover g h)
    (σ : ℝ) (V : Field) :
    factor g h (point h z) ^ 2 * (V (chart g h (point h z)) * view P h σ f z) =
      factor g h (point h z) ^ 2 * (σ * TubeLap.op h V f (chart g h (point h z))) +
      Principal g h (point h z) z (view P h σ f) := by
  have hs := (P.mul_smooth hf).smooth
  have ht : ContDiff ℝ ∞ (g.tubeField h (P.φ*f)) := hs.comp (chart_smooth P.geo h)
  have he := TubeLap.formula P.geo hz hs V
  have hm := germ P hz f
  rw [TubeLap.D,TubeLap.op,local_lap hm,hm.eq_of_nhds] at he
  rw [view_eq P hz,Principal,view,dy_smul,dy_smul,dx_smul,dx_smul,
    dyy_fast ht,dy_fast ht,dx_fast,dx_fast,TubeLap.op]
  simp only [Pi.smul_apply,smul_eq_mul,fast,Function.comp_apply]
  rw [show g.tubeField h f (point h z) = f (chart g h (point h z)) from rfl]
  rw [show g.tubeField h (P.φ*f) (point h z) = f (chart g h (point h z))
    from hm.eq_of_nhds] at he
  linear_combination σ * he

end Tangential.ModePeak
