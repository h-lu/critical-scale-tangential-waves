module
public import Proofs.ReflectLevel.Endpoint

/-! Transfer of strict comparison spaces by scalar coefficient inequalities. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

variable {X Y Z : ℝ}

structure Compare (K X Y Z η θ : ℝ) : Prop where
  xy : X < Y
  yz : Y < Z
  q₁ : X * left θ ≤ Y * left η
  q₂ : 0 < X → X * right θ ≤ Y * right η
  m₁ : Y * left η ≤ Z * left θ
  m₂ : Y * (left η + K*right η) ≤ Z * (left θ + K*right θ)

namespace Compare
variable (e : Compare K X Y Z η θ)
include e

lemma mass (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l) (hb : l ≤ K*m) :
    Y * mean η m l ≤ Z * mean θ m l := by
  change Y * (left η*m+right η*l) ≤ Z * (left θ*m+right θ*l)
  rcases le_or_gt (Y * right η) (Z * right θ) with h | h
  · linarith only [mul_le_mul_of_nonneg_right e.m₁ hm,mul_le_mul_of_nonneg_right h hl]
  linarith only [mul_le_mul_of_nonneg_right e.m₂ hm,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.le)]

lemma energy (b : Family g h u R) (hx : 0 < X) (hw : g.reflectedD h R w) :
    X * b.paired θ w ≤ Y * b.paired η w := by
  unfold Family.paired
  linarith only [mul_le_mul_of_nonneg_right e.q₁ (b.nonneg hw.1),
    mul_le_mul_of_nonneg_right (e.q₂ hx) (b.nonneg hw.2.1)]

end Compare

namespace Family
variable (b : Family g h u R)

def ratio := (mass_bound b.tube.geo).choose

lemma ratio_pos : 0 < b.ratio := (mass_bound b.tube.geo).choose_spec.1

lemma control (hw : g.reflectedD h R w) : g.mass w.2 ≤ b.ratio * g.mass w.1 :=
  (mass_bound b.tube.geo).choose_spec.2 _ _ _ b.tube hw

lemma transfer (hη : η ∈ Icc (0:ℝ) 1)
    (e : Compare b.ratio (a+b.shift) Y (c+b.shift) η θ) (hw : Pass g h u R η a w) :
    Pass g h u R θ c w := by
  have hx := b.strict hη hw
  have hy := hx.trans e.xy
  have hz := hy.trans e.yz
  obtain ⟨hd,hm,hq⟩ := (b.passes w).mp hw
  have hb : Y * g.reflectedMass η w ≤ (c+b.shift) * g.reflectedMass θ w :=
    e.mass _ _ (mass_sq_nonneg _ _) (mass_sq_nonneg _ _) (b.control hd)
  have hp := pos_of_mul_pos_right ((mul_pos hy hm).trans_le hb) hz.le
  refine (b.passes w).mpr ⟨hd,hp,lt_of_mul_lt_mul_left ?_ hx.le⟩
  calc
    _ ≤ Y * b.paired η w := e.energy b hx hd
    _ < Y * ((a+b.shift)*g.reflectedMass η w) := mul_lt_mul_of_pos_left hq hy
    _ = (a+b.shift) * (Y * g.reflectedMass η w) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hx.le

lemma compare (hη : η ∈ Icc (0:ℝ) 1)
    (e : Compare b.ratio (a+b.shift) Y (c+b.shift) η θ) (ha : a ∈ cuts g h u R n η) :
    c ∈ cuts g h u R n θ := by
  obtain ⟨v,hv⟩ := ha
  exact ⟨v,fun z hz => b.transfer hη e (hv z hz)⟩

end Family

end Tangential.ReflectLevel
