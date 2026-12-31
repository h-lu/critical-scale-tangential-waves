module
public import Proofs.Reflection.Weight

/-! The reflected component has the same squared norm in the reciprocal Jacobian measure. -/
@[expose] public noncomputable section
namespace Tangential.Reflection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Deformation Wall

variable {g : Geometry} {h y : ℝ} {u v R : Field} {w : Double}

structure Setup (g : Geometry) (h : ℝ) (R : Field) : Prop extends Tube g h where
  input : g.UnitSection h R

namespace Setup
variable (b : Setup g h R)
include b

lemma fiber (y : ℝ) : Fiber g h y R :=
  fiber_cont b.toTube b.input.2.1.continuous _

lemma unit (y : ℝ) : g.sectionPair h R R y = 1 := b.input.2.2.2.2 y

lemma isometry (hu : Fiber g h y u)
    (he : ∀ᵐ s ∂ν g h, v (y,s) = 2 * g.sectionPair h u R y * R (y,s) - u (y,s)) :
    g.sectionPair h v v y = g.sectionPair h u u y := by
  let q := g.sectionPair h u R y
  have hi := (fiber_int b.geo (b.fiber y) (b.fiber y)).const_mul (4*q^2)
  have hj := (fiber_int b.geo hu (b.fiber y)).const_mul (4*q)
  have hk := fiber_int b.geo hu hu
  rw [fiber_eq]
  refine Eq.trans (b:=∫ s, (4*q^2 * inner g h R R (y,s) -
    4*q * inner g h u R (y,s)) + inner g h u u (y,s) ∂ν g h) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [he] with s hs
    unfold inner q
    rw [hs]
    ring
  have hm : Integrable (fun s => 4*q^2 * inner g h R R (y,s) -
      4*q * inner g h u R (y,s)) (ν g h) := hi.sub hj
  rw [integral_add hm hk,integral_sub hi hj,integral_const_mul,
    integral_const_mul,← fiber_eq,← fiber_eq,← fiber_eq,b.unit]
  unfold q
  ring

lemma norm_eq (hu : L (panel g h) u) :
    normSq g h u = ∫ y in Ico 0 g.ell, g.sectionPair h u u y := by
  have hi := panel_int b.geo hu hu
  change (∫ p, inner g h u u p ∂μ (panel g h)) = _
  rw [panel_prod] at hi ⊢
  exact integral_prod _ hi

omit b in
lemma reflects (hw : g.reflectedD h R w) :
    ∀ᵐ p ∂μ (panel g h), g.tubeField h w.2.1 p =
      2 * g.projected h R w.1.1 p.1 * R p - g.tubeField h w.1.1 p :=
  restrict_panel (g:=g) (h:=h) (P:=fun p => g.tubeField h w.2.1 p =
    2 * g.projected h R w.1.1 p.1 * R p - g.tubeField h w.1.1 p) hw.2.2.2

lemma paired_fibers (hu : L (panel g h) u)
    (he : ∀ᵐ p ∂μ (panel g h), v p = 2*g.sectionPair h u R p.1*R p - u p) :
    g.sectionPair h v v =ᵐ[volume.restrict (Ico 0 g.ell)] g.sectionPair h u u := by
  have hm := panel_ae (g:=g) (h:=h) (P:=fun p => v p =
    2*g.sectionPair h u R p.1*R p - u p) he
  have hf := TubeMeasure.slice_l2 (g:=g) (h:=h) (f:=u) hu
  change ∀ᵐ y ∂volume.restrict (Ico 0 g.ell), g.sectionPair h v v y = g.sectionPair h u u y
  refine hf.mp (hm.mono fun y he' hy => ?_)
  exact b.isometry (u:=u) (v:=v) (y:=y) hy he'

lemma paired (hu : L (panel g h) u) (hv : L (panel g h) v)
    (he : ∀ᵐ p ∂μ (panel g h), v p = 2*g.sectionPair h u R p.1*R p - u p) :
    normSq g h v = normSq g h u := by
  rw [b.norm_eq hv,b.norm_eq hu]
  exact integral_congr_ae (b.paired_fibers (u:=u) (v:=v) hu he)

lemma energy_eq (hw : g.reflectedD h R w) :
    normSq g h (g.tubeField h w.2.1) = normSq g h (g.tubeField h w.1.1) :=
  b.paired (b.toTube.pull_l2 hw.1.2.1) (b.toTube.pull_l2 hw.2.1.2.1) (reflects hw)

end Setup

end Tangential.Reflection
