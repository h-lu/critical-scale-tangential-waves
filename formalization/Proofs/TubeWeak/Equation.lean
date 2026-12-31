module
public import Proofs.TubeWeak.Product

/-! A scalar second order distributional equation for every compact normal moment. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

variable {q : Line} {y : ℝ}

structure State (g : Geometry) (h : ℝ) (R V : Field) (η : ℝ) (w : Double) : Prop where
  setup : Setup g h R
  potential : ContDiffOn ℝ ∞ V g.Ω
  domain : g.reflectedD h R w
  test : ∀ φ ψ, testOn g.Ω φ → testOn g.Ω ψ → g.reflectedD h R (jet φ,jet ψ) →
    mean η (eval g h V w.1.1 φ) (eval g h V w.2.1 ψ) = 0

lemma state (hg : g.Admissible) (hu : g.Solution h u) (hr : g.UnitSection h R)
    (hw : g.reflectedMode h u R η a w) : State g h R (pot g h u a) η w := by
  obtain ⟨S⟩ := system_of_smooth hg hu.1 (hu.potential_smooth hg)
  exact ⟨⟨⟨hg,hu.1⟩,hr⟩,regular hg hu a,hw.1,fun _ _ => paired_test S hw⟩

def mix (η : ℝ) (f k : Line) : Line := fun t => mean η (f t) (k t)

def velocity (g : Geometry) (h : ℝ) (R : Field) (η : ℝ) (w : Double) (r : Field) :=
  mix η (g.projected h (TubeLap.B g h r) w.1.1)
    (g.projected h (TubeLap.B g h (mirror g h R r)) w.2.1)

def load (g : Geometry) (h : ℝ) (R V : Field) (η : ℝ) (w : Double) (r : Field) :=
  mix η (g.projected h (TubeLap.D g h V r) w.1.1)
    (g.projected h (TubeLap.D g h V (mirror g h R r)) w.2.1)

def equation (T h : ℝ) (m l d : Line) :=
  ∀ q : Line, ContDiff ℝ ∞ q → Function.Periodic q T →
    (∫ y in Ico 0 T, -(h^2)*deriv (deriv q) y * m y + h*deriv q y * l y + q y * d y) = 0

namespace State
variable (b : State g h R V η w) (hr : TubeLap.Profile g h r)
include b hr

lemma average (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q g.ell) :
    (∫ y in H g, mean η (expr g h V w.1.1 r q y)
      (expr g h V w.2.1 (mirror g h R r) q y)) = 0 := by
  have hs := hr.times hq hp
  have hm := moving b.setup hr
  have ht := hm.times hq hp
  have he := b.test _ _ (hs.physical b.setup) (ht.physical b.setup) (separated b.setup hr hq hp)
  rw [test_eval b.setup b.domain.1.2.1 hs b.potential,
    test_eval b.setup b.domain.2.1.2.1 ht b.potential] at he
  have hi := (expr_int b.setup hr b.potential hq hp b.domain.1.2.1).const_mul ((1+η)/2)
  have hj := (expr_int b.setup hm b.potential hq hp b.domain.2.1.2.1).const_mul ((1-η)/2)
  unfold mean at he ⊢
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  unfold expr
  apply mul_left_cancel₀ b.setup.pos.ne'
  linarith only [he]

theorem moments : equation g.ell h (g.projected h r w.1.1)
    (velocity g h R η w r) (load g h R V η w r) := by
  intro q hq hp
  refine Eq.trans ?_ (b.average hr hq hp)
  apply integral_congr_ae
  filter_upwards [expand b.setup hr b.potential hq b.domain.1.2.1,
    expand b.setup (moving b.setup hr) b.potential hq b.domain.2.1.2.1,
    weak_pair b.setup b.domain hr] with y h₁ h₂ h₃
  simp only [h₁,h₂,h₃,velocity,load,mix,mean]
  ring

end State

end Tangential.TubeWeak
