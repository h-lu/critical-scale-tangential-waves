module
public import Proofs.PhaseReference.Lift

/-! Inserting the inner cutoff preserves the first-order equations to every order. -/
@[expose] public noncomputable section
namespace Tangential.PhaseReference
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseBound PhaseWindow PhaseMetric TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t y s r : ℝ} {x z : Pt} {u v : Field} {f : Profile} {n : ℕ}

variable {F : ℝ → Profile} {K : ℝ → Speed}

lemma same (I n) (F : ℝ → Profile) : Moderate (PhaseWindow.window I) n (F-F) := by
  rw [sub_self]
  exact Jets.zero

lemma equal_speed (I n) (K : ℝ → Speed) : Bounded (actions I) n (K-K) := by
  rw [sub_self]
  exact Jets.zero

variable (d : Built g c A I)

def cut := mask d.χ * d.W
def conjugate := (d.approx.metric g)⁻¹ * PhaseWindow.move d.K (cut d)
def defect := equation (d.approx.metric g) (d.approx.extendedB g c A)
  d.K (cut d) (conjugate d)
def error := (d.approx.metric g)⁻¹ * defect d

lemma truncate (n : ℕ) : Close I n (cut d) d.W := by
  apply Close.of_right (actualW d)
  rw [cut,show mask d.χ * d.W - d.W = (mask d.χ - 1) * d.W by ring]
  exact (mask_error d.inner (by norm_num) I n).times (actualW d)

lemma momentum (n : ℕ) : Close I n (conjugate d) (d.approx.momentum g) := by
  have hw := (truncate d n).move d.geo (actualK d) (equal_speed I n d.K)
  refine (hw.factor (PhaseMetric.inverse d) (same I n _)).near_right ?_
  refine Eventually.of_forall fun t x _ => Eventually.of_forall fun z => ?_
  change (d.approx.metric g t z)⁻¹ * PhaseWindow.move d.K d.W t z =
    PhaseWindow.move d.K d.W t z / d.approx.metric g t z
  rw [div_eq_inv_mul]

lemma comparison (n : ℕ) : Close I n (defect d) (PhaseDefect.physical d) := by
  have hw := truncate d n
  have ha := PhaseMetric.bound d
  have hu := hw.factor (PhaseTrace.upper d) (same I n _)
  have hv := ((hu.scale 2).sub (hw.mul hw)).factor ha (same I n _)
  have hs := (hw.normal.factor ha (same I n _)).normal
  have ht := (momentum d n).move d.geo (actualK d) (equal_speed I n _)
  exact (hv.sub hs).sub ht

lemma flat_error (n : ℕ) : Rapid (PhaseWindow.window I) n (error d) := by
  have he := (comparison d n).transfer (PhaseDefect.force d n)
  have hf := (PhaseMetric.inverse d).times he
  rwa [zero_add] at hf

end Tangential.PhaseReference
