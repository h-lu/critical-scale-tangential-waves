module
public import Proofs.PeriodicWeak.Constant

/-! An explicit weak first derivative and a continuous representative of the moment. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

open MovingTest

def slope (h C : ℝ) (l d : Line) (x : ℝ) :=
  (h^2)⁻¹ * (prim d x - h*l x + C)

lemma slope_loc (hl : LocallyIntegrable l volume) (hd : LocallyIntegrable d volume) (h C : ℝ) :
    LocallyIntegrable (slope h C l d) volume :=
  (((continuous_prim hd).locallyIntegrable.sub (hl.smul h)).add
    (continuous_const (y:=C)).locallyIntegrable).smul ((h^2)⁻¹)

lemma slope_pair (hl : LocallyIntegrable l volume) (hd : LocallyIntegrable d volume)
    (hq : compactLine q) (h C : ℝ) : J (slope h C l d) q =
      (h^2)⁻¹ * (J (prim d) q - h * J l q + C * ∫ x, q x) := by
  have hi := int (continuous_prim hd).locallyIntegrable hq
  have hj := (int hl hq).const_mul h
  have hk := (hq.1.continuous.integrable_of_hasCompactSupport (μ:=volume) hq.2).const_mul C
  unfold J
  rw [← integral_const_mul C,← integral_const_mul h,← integral_sub hi hj]
  erw [← integral_add (hi.sub hj) hk,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp only [slope,Pi.sub_apply];ring

structure Relation (h : ℝ) (m l d : Line) : Prop where
  pos : 0 < h
  first : LocallyIntegrable m volume
  vel : LocallyIntegrable l volume
  src : LocallyIntegrable d volume
  weak : WeakEquation h m l d

namespace Relation
variable (b : Relation h m l d)
include b

lemma slope_exists : ∃ C, LineForm.Weak m (slope h C l d) := by
  obtain ⟨C,hC⟩ := affine b.first b.vel b.src b.weak
  refine ⟨C,(LineForm.weak_iff b.first (slope_loc b.vel b.src h C)).mpr fun φ => ?_⟩
  have hh := hC φ.1 φ.2
  unfold value at hh
  change J m (deriv φ.1) = -J (slope h C l d) φ.1
  rw [slope_pair b.vel b.src φ.2]
  have hp := b.pos
  field_simp
  linarith only [hh]

lemma continuous : m =ᵐ[volume] continuousRep m ∧ Continuous (continuousRep m) := by
  obtain ⟨C,hC⟩ := b.slope_exists
  exact continuousRep_spec hC (slope_loc b.vel b.src h C)

end Relation

end Tangential.PeriodicWeak
