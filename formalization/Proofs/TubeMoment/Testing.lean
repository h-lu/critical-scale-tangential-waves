module
public import Proofs.TubeMoment.Adjoint

/-! Testing the second component on the distinguished direction and transferring both derivatives. -/
@[expose] public noncomputable section
namespace Tangential.TubeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak PeriodicWeak MovingTest

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

def adj (g : Geometry) (h : ℝ) (R V f : Field) :=
  dual h (moment g h f R) (other g h R f (TubeLap.B g h R))
    (other g h R f (TubeLap.D g h V R))

variable (b : TubeWeak.State g h R V η w)
include b

lemma adj_reg : Scalar g.ell (adj g h R V w.1.1) := by
  have hr := TubeLap.base b.setup
  exact dual_reg (scalar b hr) (both b (hr.velocity b.setup))
    (both b (hr.action b.setup b.potential)) _

lemma test_second (hq : Scalar g.ell q) :
    TubeWeak.eval g h V w.2.1 (extend g h (liftLine q * R)) =
      h * ∫ y in TubeWeak.H g, q y * adj g h R V w.1.1 y := by
  have hr := TubeLap.base b.setup
  have hb := hr.velocity b.setup
  have hd := hr.action b.setup b.potential
  rw [test_eval b.setup b.domain.2.1.2.1 (hq.test hr) b.potential]
  apply congrArg (h * ·)
  refine Eq.trans ?_ (adjoint b.setup.geo.length (scalar b hr) (both b hb) (both b hd) hq h)
  apply integral_congr_ae
  filter_upwards [TubeWeak.expand b.setup hr b.potential hq.smooth b.domain.2.1.2.1,
    ae_restrict_of_ae (common b),ae_restrict_of_ae (second b hb),ae_restrict_of_ae (second b hd)]
    with y hy hc hk he
  exact hy.trans (by rw [hc,hk,he];rfl)

lemma common_profile : TubeLap.Profile g h (liftLine (moment g h w.1.1 R) * R) :=
  (scalar b (TubeLap.base b.setup)).test (TubeLap.base b.setup)

def part (g : Geometry) (h : ℝ) (R f : Field) :=
  extend g h (liftLine (moment g h f R) * R)

lemma part_test : testOn g.Ω (part g h R w.1.1) :=
  (common_profile b).physical b.setup

lemma represents : w.2.1 =ᵐ[μ g.Ω] (2:ℝ) • part g h R w.1.1 - w.1.1 := by
  refine b.setup.toTube.transfer (P:=fun x => w.2.1 x =
    2 * part g h R w.1.1 x - w.1.1 x) ?_ ?_
  · filter_upwards [reflection b,ae_restrict_mem panel_measurable] with p hp hh
    rw [part,on_tube b.setup.toTube (common_profile b).toTab (panel_subset hh),
      Pi.mul_apply,liftLine,← mul_assoc]
    exact hp
  filter_upwards [ae_restrict_mem (outside_measurable b.setup.geo),b.domain.2.2.1] with x hx he
  rw [part,off_tube b.setup.toTube (show x ∉ zone g from not_lt.mpr hx.2),
    mul_zero,zero_sub,he]

end Tangential.TubeMoment
