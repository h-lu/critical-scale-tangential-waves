module
public import Proofs.PhaseOrbit.Direction

/-! Integration by parts for the lifted fields and bilinear identities for their averages. -/
@[expose] public noncomputable section
namespace Tangential.PhaseOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

lemma mean_mul (u v w : Data) (p : Point) :
    mean (u*v) w p = mean u (v*w) p := by
  unfold mean pair wave
  simp only [Pi.mul_apply,mul_assoc]

lemma mean_zero (u : Data) (p : Point) : mean 0 u p = 0 := by
  simp [mean,pair,wave]

lemma mean_const (r : ℝ) (u v : Data) (p : Point) :
    mean (r • u) v p = r * mean u v p := by
  change pair (some tau) (r • wave u p) (wave v p) / tau = _
  rw [pair_smul,mul_div_assoc,mean]

lemma mean_scale {k : Point → ℝ} (hp : ∀ t, k (sweep p t) = k p) (u v : Data) :
    mean (scalar k*u) v p = k p * mean u v p := by
  have he : wave (scalar k*u) p = k p • wave u p := by
    funext z
    simp only [wave,Pi.mul_apply,scalar,hp,Pi.smul_apply,smul_eq_mul]
  rw [mean,he,pair_smul,mul_div_assoc,mean]

variable (hs : Stable U) (hu : Family U u) (hv : Family U v)
include hs hu hv

lemma mean_add (hw : Family U w) (hp : p ∈ U) :
    mean (u+v) w p = mean u w p + mean v w p := by
  change pair (some tau) (wave u p + wave v p) (wave w p) / tau = _
  rw [pair_add (wave_core hs hu hp).l2 (wave_core hs hv hp).l2 (wave_core hs hw hp).l2,
    add_div,mean,mean]

lemma mean_sub (hw : Family U w) (hp : p ∈ U) :
    mean (u-v) w p = mean u w p - mean v w p := by
  change pair (some tau) (wave u p - wave v p) (wave w p) / tau = _
  rw [pair_sub (wave_core hs hu hp).l2 (wave_core hs hv hp).l2 (wave_core hs hw hp).l2,
    sub_div,mean,mean]

lemma mean_normal (hp : p ∈ U) :
    mean (dn u) v p + mean u (dn v) p = 0 := by
  have a := wave_core hs hu hp
  have b := wave_core hs hv hp
  have h : (∫ x in region (some tau), (dx (wave u p)*wave v p+wave u p*dx (wave v p)) x) = 0 :=
    ((a.form tau_pos).pair.1.mul (b.form tau_pos).pair.1).x_zero
  rw [integral_add' (a.first.l2.integrable_mul b.l2) (a.l2.integrable_mul b.first.l2)] at h
  rw [mean,mean,← add_div,← wave_x,← wave_x]
  exact (congrArg (· / tau) h).trans (zero_div _)

lemma mean_angular (hp : p ∈ U) :
    mean (theta u) v p + mean u (theta v) p = 0 := by
  have a := wave_core hs hu hp
  have b := wave_core hs hv hp
  have h : (∫ x in region (some tau), (dy (wave u p)*wave v p+wave u p*dy (wave v p)) x) = 0 :=
    ((a.form tau_pos).pair.2.mul (b.form tau_pos).pair.2).y_zero
  rw [integral_add' (a.second.l2.integrable_mul b.l2) (a.l2.integrable_mul b.second.l2)] at h
  rw [mean,mean,← add_div,← wave_y hs hu hp,← wave_y hs hv hp]
  exact (congrArg (· / tau) h).trans (zero_div _)

omit hv in
lemma mean_self (hp : p ∈ U) : mean u (theta u) p = 0 := by
  have h := mean_angular hs hu hu hp
  rw [mean_comm (theta u)] at h
  linarith

end Tangential.PhaseOrbit
