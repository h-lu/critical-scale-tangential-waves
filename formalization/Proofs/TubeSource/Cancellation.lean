module
public import Proofs.TubeSource.Projection

/-! Cancellation of the second tangential derivative in the smooth physical equation. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

def backward (g : Geometry) (h : ℝ) (R f r : Field) :=
  g.projected h (mirror g h R r) f

def rhs (g : Geometry) (h : ℝ) (R V : Field) (f : Field) (p : Pt) :=
  let B := TubeLap.B g h R
  let D := TubeLap.D g h V R
  let q := g.projected h R f
  h * deriv q p.1 * B p + q p.1 * D p +
    (h * deriv (backward g h R f B) p.1 - backward g h R f D p.1) * R p

namespace ClassicalMode
variable (k : ClassicalMode g h R V η w f)
include k

lemma backward_eq (hr : TubeLap.Profile g h r) :
    backward g h R f r = other g h R w.1.1 r :=
  k.proj (moving k.setup hr)

theorem inner_equation {p : Pt} (hp : p ∈ cover g h) :
    factor g h p ^ 2 * TubeLap.op h V f (chart g h p) = (1-η) * rhs g h R V f p := by
  have hr := TubeLap.base k.setup
  have hx := k.eq (zone_subset k.setup.geo (maps k.setup.geo hp))
  have he := (scalar k.toState hr).smooth
  rw [hx,TubeSource.read k.toState hp,TubeLap.product he hr.smooth,rhs]
  rw [k.proj hr,k.backward_eq (hr.velocity k.setup),k.backward_eq (hr.action k.setup k.potential)]
  simp only [adj,dual,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma exterior {x : Pt} (hx : x ∈ g.Ω) (ho : x ∉ zone g) :
    TubeLap.op h V f x = 0 := by
  have ha := TubeWeak.op_zero (V:=V) k.setup (common_profile k.toState) ho
  have hh : extra g h R V w.1.1 x = 0 := off_tube k.setup.toTube ho
  rw [k.eq hx,driver,Pi.smul_apply,Pi.sub_apply,hh,part,ha,sub_zero,smul_zero]

lemma identity (r : Field) (hr : TubeLap.Profile g h r) (y : ℝ) :
    h^2 * deriv (deriv (g.projected h r f)) y +
      h * deriv (TubeWeak.mix η (g.projected h (TubeLap.B g h r) f)
        (backward g h R f (TubeLap.B g h (mirror g h R r)))) y =
      TubeWeak.mix η (g.projected h (TubeLap.D g h V r) f)
        (backward g h R f (TubeLap.D g h V (mirror g h R r))) y := by
  have b := k.toState
  have hm := moving k.setup hr
  have h₁ := hr.velocity k.setup
  have h₂ := hm.velocity k.setup
  have h₃ := hr.action k.setup k.potential
  have h₄ := hm.action k.setup k.potential
  rw [k.proj hr,k.proj h₁,k.proj h₃,k.backward_eq h₂,k.backward_eq h₄]
  exact (TubeMoment.equation b hr).ode (TubeMoment.continuous b hr).1
    (TubeMoment.continuous b hr).2 (combine b h₁ h₂)
    ((average_c (TubeMoment.smooth b h₁) (TubeMoment.smooth b (moving k.setup h₂)) η).differentiable
      (by simp)) (combine b h₃ h₄)
    (average_c (TubeMoment.smooth b h₃) (TubeMoment.smooth b (moving k.setup h₄)) η).continuous y

end ClassicalMode

end Tangential.TubeSource
