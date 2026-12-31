module
public import Proofs.ReflectLift.Jet
public import Proofs.Levels.Multiplicity

/-! Shifted energy and strict variational thresholds for the reflected problem. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

abbrev Pass (g : Geometry) (h : ℝ) (u R : Field) (η a : ℝ) :=
  Below (g.reflectedD h R) (g.reflectedMass η) (g.reflectedForm h u η) a

def cuts (g : Geometry) (h : ℝ) (u R : Field) (n : ℕ) (η : ℝ) :=
  {a : ℝ | Directions ℝ (Pass g h u R η a) (n+1)}

def left (η : ℝ) := (1+η)/2
def right (η : ℝ) := (1-η)/2

lemma weights (hη : η ∈ Icc (0:ℝ) 1) : 0 < left η ∧ 0 ≤ right η :=
  ⟨by unfold left; linarith [hη.1],div_nonneg (sub_nonneg.mpr hη.2) (by norm_num)⟩

lemma up (ha : a ∈ cuts g h u R n η) (hac : a ≤ c) : c ∈ cuts g h u R n η := by
  obtain ⟨f,hf⟩ := ha
  refine ⟨f,fun z hz => ?_⟩
  obtain ⟨hd,hp,hq⟩ := hf z hz
  exact ⟨hd,hp,hq.trans_le (mul_le_mul_of_nonneg_right hac hp.le)⟩

structure Family (g : Geometry) (h : ℝ) (u R : Field) where
  tube : Setup g h R
  S : Wall.System g h u
  r : S.Resolution

namespace Family
variable (b : Family g h u R)

abbrev shift := b.S.offset

def energy (v : Jet) := g.Q h u v + b.shift * g.mass v

def paired (η : ℝ) (w : Double) := left η * b.energy w.1 + right η * b.energy w.2

lemma shifted (η : ℝ) (w : Double) :
    b.paired η w = g.reflectedForm h u η w + b.shift * g.reflectedMass η w := by
  unfold paired energy Geometry.reflectedForm Geometry.reflectedMass mean left right
  ring

lemma nonneg {v : Jet} (hv : HOne g.Ω v) : 0 ≤ b.energy v := by
  obtain ⟨x,hx⟩ := encode hv
  obtain ⟨C,hC,hl⟩ := b.S.coercive
  exact (show 0 ≤ C * ‖x‖ * ‖x‖ by positivity).trans ((hl x).trans_eq (b.S.diagonal hx))

lemma paired_nonneg (hη : η ∈ Icc (0:ℝ) 1) (hw : g.reflectedD h R w) :
    0 ≤ b.paired η w :=
  add_nonneg (mul_nonneg (weights hη).1.le (b.nonneg hw.1))
    (mul_nonneg (weights hη).2 (b.nonneg hw.2.1))

lemma passes (w : Double) : Pass g h u R η a w ↔ g.reflectedD h R w ∧
    0 < g.reflectedMass η w ∧ b.paired η w < (a+b.shift)*g.reflectedMass η w := by
  unfold Pass Below
  rw [b.shifted,add_mul,add_lt_add_iff_right]

lemma strict (hη : η ∈ Icc (0:ℝ) 1) (hw : Pass g h u R η a w) : 0 < a + b.shift := by
  obtain ⟨hd,hp,hq⟩ := (b.passes w).mp hw
  exact pos_of_mul_pos_left ((b.paired_nonneg hη hd).trans_lt hq) hp.le

include b in
lemma bounded (hη : η ∈ Icc (0:ℝ) 1) : BddBelow (cuts g h u R n η) := by
  refine ⟨-b.shift,fun a ha => ?_⟩
  obtain ⟨f,hf,_⟩ := basis_test (show Directions ℝ (Pass g h u R η a) (n+1) from ha)
  linarith only [b.strict hη (hf 0)]

end Family

end Tangential.ReflectLevel
