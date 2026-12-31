module
public import Proofs.TubeWeak.Mirror

/-! Preservation of the weighted pairing on each normal fiber, including one weak argument. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

variable {q : Line} {y : ℝ}

variable {k : Field}

lemma coeff_swap (g : Geometry) (h y : ℝ) (r R : Field) :
    g.sectionPair h R r y = g.sectionPair h r R y := by
  rw [fiber_eq,fiber_eq]
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [Reflection.inner,mul_comm])

variable (b : Setup g h R)
include b

lemma line_reflect (hf : Fiber g h y f) (hr : Fiber g h y r)
    (he : ∀ᵐ s ∂ν g h, k (y,s) = 2 * g.sectionPair h f R y * R (y,s) - f (y,s)) :
    g.sectionPair h k r y =
      2*g.sectionPair h f R y * g.sectionPair h r R y - g.sectionPair h f r y := by
  have hx := (fiber_int b.geo (b.fiber y) hr).const_mul (2*g.sectionPair h f R y)
  have hy := fiber_int b.geo hf hr
  rw [coeff_swap g h y R r,fiber_eq g h y k r,fiber_eq g h y R r,fiber_eq g h y f r,
    ← integral_const_mul,← integral_sub hx hy]
  apply integral_congr_ae
  filter_upwards [he] with s hs
  simp only [Reflection.inner,hs]
  ring

lemma line_pair (hf : Fiber g h y f) (hr : TubeLap.Profile g h r)
    (he : ∀ᵐ s ∂ν g h, k (y,s) = 2 * g.sectionPair h f R y * R (y,s) - f (y,s)) :
    g.sectionPair h k (mirror g h R r) y = g.sectionPair h f r y := by
  have hm : ∀ᵐ s ∂ν g h, mirror g h R r (y,s) =
      2 * g.sectionPair h r R y * R (y,s) - r (y,s) :=
    Eventually.of_forall fun _ => mirror_eq _ _ _ _ _
  rw [line_reflect b hf (on_line b (moving b hr) y) he,
    line_reflect b (on_line b hr y) (b.fiber y) hm,b.unit,
    coeff_swap g h y (mirror g h R r) f,line_reflect b (on_line b hr y) hf hm,
    coeff_swap g h y f r]
  ring

lemma weak_pair (hw : g.reflectedD h R w) (hr : TubeLap.Profile g h r) :
    g.projected h (mirror g h R r) w.2.1 =ᵐ[volume.restrict (H g)] g.projected h r w.1.1 := by
  have hh := panel_ae (g:=g) (h:=h) (P:=fun p => g.tubeField h w.2.1 p =
    2 * g.projected h R w.1.1 p.1 * R p - g.tubeField h w.1.1 p) (Setup.reflects hw)
  filter_upwards [b.toTube.fibers hw.1.2.1,hh] with y hy hk
  exact line_pair b (f:=g.tubeField h w.1.1) (k:=g.tubeField h w.2.1) hy hr hk

end Tangential.TubeWeak
