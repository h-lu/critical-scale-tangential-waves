module
public import Proofs.TubeMoment.Regular

/-! Smooth periodic representatives for both components and the common distinguished moment. -/
@[expose] public noncomputable section
namespace Tangential.TubeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak PeriodicWeak MovingTest

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

structure Scalar (T : ℝ) (q : Line) : Prop where
  smooth : ContDiff ℝ ∞ q
  periodic : Function.Periodic q T

variable {T : ℝ} {p : Line}

lemma Scalar.der (hq : Scalar T q) : Scalar T (deriv q) :=
  ⟨(contDiff_infty_iff_deriv.mp hq.smooth).2,hq.periodic.deriv⟩

lemma Scalar.smul (hq : Scalar T q) (c : ℝ) : Scalar T (c • q) :=
  ⟨hq.smooth.const_smul c,fun y => congrArg (c * ·) (hq.periodic y)⟩

lemma Scalar.sub (hq : Scalar T q) (hp : Scalar T p) : Scalar T (q-p) :=
  ⟨hq.smooth.sub hp.smooth,fun y => congrArg₂ (· - ·) (hq.periodic y) (hp.periodic y)⟩

lemma Scalar.add (hq : Scalar T q) (hp : Scalar T p) : Scalar T (q+p) :=
  ⟨hq.smooth.add hp.smooth,fun y => congrArg₂ (· + ·) (hq.periodic y) (hp.periodic y)⟩

lemma Scalar.test (hq : Scalar g.ell q) (hr : TubeLap.Profile g h r) :
    TubeLap.Profile g h (liftLine q * r) := hr.times hq.smooth hq.periodic

lemma projected (b : Setup g h R) (hf : ContDiffOn ℝ ∞ f g.Ω) :
    Scalar g.ell (g.projected h R f) :=
  ⟨ReflectLift.regular b (n:=⊤) hf,b.periodic _⟩

lemma mirror_self (b : Setup g h R) : mirror g h R R = R := by
  ext p
  rw [mirror_eq,b.unit]
  ring

def other (g : Geometry) (h : ℝ) (R f r : Field) :=
  moment g h f (mirror g h R r)

variable (b : TubeWeak.State g h R V η w)
include b

lemma scalar (hr : TubeLap.Profile g h r) : Scalar g.ell (moment g h w.1.1 r) :=
  ⟨smooth b hr,period b hr⟩

lemma both (hr : TubeLap.Profile g h r) : Scalar g.ell (other g h R w.1.1 r) :=
  scalar b (moving b.setup hr)

lemma common : g.projected h R w.2.1 =ᵐ[volume] moment g h w.1.1 R := by
  simpa only [mirror_self b.setup] using second b (TubeLap.base b.setup)

lemma reflection :
    ∀ᵐ p ∂μ (panel g h), g.tubeField h w.2.1 p =
      2*moment g h w.1.1 R p.1*R p - g.tubeField h w.1.1 p := by
  have he := (continuous b (TubeLap.base b.setup)).1
  have ht : ∀ᵐ p ∂μ (panel g h), g.projected h R w.1.1 p.1 = moment g h w.1.1 R p.1 :=
    lift_first (P:=fun y => g.projected h R w.1.1 y = moment g h w.1.1 R y)
      (ae_restrict_of_ae he)
  filter_upwards [Setup.reflects b.domain,ht] with p hp hh
  rw [hp,hh]

end Tangential.TubeMoment
