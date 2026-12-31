module
public import Proofs.TubeMoment.Testing

/-! Push the adjoint coefficient to physical mass measure with two inverse metric factors. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

def weighted (g : Geometry) (h : ℝ) (r : Field) (p : Pt) :=
  r p / factor g h p ^ 2

def push (g : Geometry) (h : ℝ) (r : Field) := extend g h (weighted g h r)

variable (b : Setup g h R)

include b in
lemma profile (hr : TubeLap.Profile g h r) : TubeLap.Profile g h (weighted g h r) := by
  refine globalize b ⟨fun s y => ?_,fun p hp => ?_⟩ ?_
  · simp only [weighted,hr.periodic s y,factor_period b.geo]
  · simp only [weighted,hr.zero p hp,zero_div]
  exact hr.smooth.contDiffOn.div ((factor_smooth b.geo h).contDiffOn.pow 2)
    fun _ hp => pow_ne_zero _ (factor_pos b.geo hp).ne'

include b in
lemma push_test (hr : TubeLap.Profile g h r) : testOn g.Ω (push g h r) :=
  (profile b hr).physical b

include b in
lemma push_eq (hr : TubeLap.Profile g h r) {p : Pt} (hp : p ∈ cover g h) :
    push g h r (chart g h p) = r p / factor g h p ^ 2 :=
  (profile b hr).pull b hp

include b in
lemma pairing (hr : TubeLap.Profile g h r) (hf : L g.Ω f) :
    (∫ x in g.Ω, f x * push g h r x) = h * ∫ y in TubeWeak.H g, g.projected h r f y := by
  have he (x) (hx : x ∉ zone g) : f x * push g h r x = 0 :=
    mul_eq_zero_of_right _ (off_tube b.toTube hx)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    he x (mt (fun h => zone_subset b.geo h) hx)),← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    b.toTube.volume_eq,← TubeWeak.integral b hf hr,← integral_const_mul]
  apply setIntegral_congr_fun panel_measurable
  intro p hp
  have ha := (factor_pos b.geo (panel_subset hp)).ne'
  dsimp only
  rw [Reflection.inner,push_eq b hr (panel_subset hp)]
  change _ = h * (f (chart g h p) * r p / factor g h p)
  field_simp

include b in
lemma pairing_scalar (hq : Scalar g.ell q) (hf : L g.Ω f) :
    (∫ x in g.Ω, f x * push g h (liftLine q * R) x) =
      h * ∫ y in TubeWeak.H g, g.projected h R f y * q y := by
  rw [pairing b (hq.test (TubeLap.base b)) hf]
  apply congrArg (h * ·)
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change g.sectionPair h _ (liftLine q * R) y = _
    rw [coeff_swap g h y (liftLine q * R),factor_out,coeff_swap g h y _ R,mul_comm]; rfl

end Tangential.TubeSource
