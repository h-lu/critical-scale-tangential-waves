module
public import Proofs.TwistTest.Separate
public import Proofs.Twist.Null
public import Proofs.Twist.Moment

/-! Translation supplies the integer-twist kernel in the original units. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate
open Twist

variable {c : Cells} {T β η : ℝ} {W Z : Field}

def kernelJet (W : Field) : CJet := embed (jet (dy W))

lemma fixed_translation (h : Ends.Facts c W T) (hz : UnitFrame W Z) (hb : IntegerTwist β) :
    Fixed T β Z (kernelJet W) := by
  apply diagonal_twist hz.toFrame (embed_domain hb h.mode.form)
  intro z
  obtain ⟨a,ha,_⟩ := hz.aligned z
  refine ⟨a,fun s => ?_⟩
  change (dy W (s,z) : ℂ) = (a : ℂ) * (Z (s,z) : ℂ)
  rw [ha,Complex.ofReal_mul]

lemma invariant (h : Ends.Facts c W T) (hb : IntegerTwist β) {v : CJet}
    (hv : TwistDomain T β v) : twistQ T (c.U W) (v + kernelJet W) = twistQ T (c.U W) v := by
  rw [twistQ,twistQ,kernelJet,reJet_add,imJet_add,embed_re,embed_im,add_zero,
    add_free h.matched h.mode (integer_form hb hv).1]

lemma translation (h : Ends.Facts c W T) (hz : UnitFrame W Z) (hb : IntegerTwist β)
    (hη : η ∈ Icc (0:ℝ) 1) :
    kernel (twistD T β Z) (cMass T) (complexQ T (c.U W) η) (kernelJet W,kernelJet W) := by
  refine (complex_laws hz h.matched T β hη).to_kernel
    ⟨fixed_translation h hz hb,fun v hv => ?_⟩ ?_
  · exact congrArg₂ (mean η) (invariant h hb hv.1) (invariant h hb hv.2.1)
  change 0 < twistMass T (embed (jet (dy W)))
  rw [embed_mass]
  exact free_mass h.mode hz.toFrame

lemma integer_counts (hc : c.Planar) (hw : Wave c.upper W T) (hz : UnitFrame W Z)
    (hη : η ∈ Icc (0:ℝ) 1) (hb : IntegerTwist β) :
    Count ℂ (Below (twistD T β Z) (cMass T) (complexQ T (c.U W) η) 0) 1 ∧
    Count ℂ (kernel (twistD T β Z) (cMass T) (complexQ T (c.U W) η)) 1 := by
  have h := Ends.facts hc hw
  have hl := complex_laws hz h.matched T β hη
  obtain ⟨d,hd,he⟩ := wave_exclusion hc hw hz.toFrame hη β
  obtain ⟨v,hv,hq⟩ := first_negative h hz β
  exact hl.one_one hd he (hv.neg h.matched hz hη hq) (hl.null_dir (translation h hz hb hη))

lemma other_counts (hc : c.Planar) (hw : Wave c.upper W T) (hz : UnitFrame W Z)
    (hη : η ∈ Icc (0:ℝ) 1) (hb : ¬ IntegerTwist β) :
    Count ℂ (Below (twistD T β Z) (cMass T) (complexQ T (c.U W) η) 0) 2 ∧
    Count ℂ (kernel (twistD T β Z) (cMass T) (complexQ T (c.U W) η)) 0 := by
  have h := Ends.facts hc hw
  obtain ⟨d,hd,he⟩ := wave_exclusion hc hw hz.toFrame hη β
  exact (complex_laws hz h.matched T β hη).two_zero hd he (second_negative h hz hη hb)

end Tangential.TwistTest

