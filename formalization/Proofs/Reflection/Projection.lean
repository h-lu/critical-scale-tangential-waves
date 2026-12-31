module
public import Proofs.Reflection.Comparison

/-! Linearity of the normal coefficient, including all arclength translates. -/
@[expose] public noncomputable section
namespace Tangential.Reflection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Deformation Wall

variable {g : Geometry} {h y : ℝ} {u v R : Field}

lemma tube_period (hg : g.Admissible) (h y s : ℝ) (u : Field) :
    g.tubeField h u (y+g.ell,s) = g.tubeField h u (y,s) :=
  congrArg u (chart_period hg h y s)

lemma tube_add (g : Geometry) (h : ℝ) (u v : Field) (p : Pt) :
    g.tubeField h (u+v) p = g.tubeField h u p + g.tubeField h v p := rfl

lemma tube_smul (g : Geometry) (h a : ℝ) (u : Field) (p : Pt) :
    g.tubeField h (a • u) p = a * g.tubeField h u p := rfl

lemma projected_smul (g : Geometry) (h : ℝ) (R u : Field) (a y : ℝ) :
    g.projected h R (a • u) y = a * g.projected h R u y := by
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp only [inner,tube_smul,mul_assoc,mul_div_assoc]

lemma lift_first {P : ℝ → Prop} (hp : ∀ᵐ y ∂volume.restrict (Ico 0 g.ell), P y) :
    ∀ᵐ p ∂μ (panel g h), P p.1 := by
  rw [panel_prod]
  exact Measure.quasiMeasurePreserving_fst.ae hp

namespace Setup
variable (b : Setup g h R)
include b

lemma periodic (u : Field) : Function.Periodic (g.projected h R u) g.ell := by
  intro y
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [inner,tube_period b.geo,b.input.2.2.2.1 y s,factor_period b.geo]

lemma add_fiber (hu : Fiber g h y (g.tubeField h u)) (hv : Fiber g h y (g.tubeField h v)) :
    g.projected h R (u+v) y = g.projected h R u y + g.projected h R v y := by
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq,fiber_eq,← integral_add (fiber_int b.geo hu (b.fiber y))
    (fiber_int b.geo hv (b.fiber y))]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp only [inner,tube_add,add_mul,add_div]

lemma add_ae (hu : L g.Ω u) (hv : L g.Ω v) :
    ∀ᵐ p ∂μ (cover g h), g.projected h R (u+v) p.1 =
      g.projected h R u p.1 + g.projected h R v p.1 := by
  refine from_panel b.geo ?_ (lift_first (P:=fun y => g.projected h R (u+v) y =
    g.projected h R u y + g.projected h R v y) ?_)
  · intro s y
    simp only [b.periodic (u+v) y,b.periodic u y,b.periodic v y]
  filter_upwards [b.toTube.fibers hu,b.toTube.fibers hv] with y hy ht
  exact b.add_fiber hy ht

end Setup

end Tangential.Reflection
