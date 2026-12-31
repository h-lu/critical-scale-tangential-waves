module
public import Proofs.HalfGap.Boundary

/-! The corresponding half-line flux computed using only the whole-plane weak equation. -/
@[expose] public noncomputable section
namespace Tangential.HalfGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open Ends

variable {c : Cells} {f U : Field} {v : Jet}

lemma plane_strip (hv : CellForm none v) : StripTest Ends.H v :=
  restrict_test isOpen_univ open_H (subset_univ _) ⟨hv.1,hv.2.1⟩

lemma ramp_form (hv : CellForm none v) {e : ℝ} (he : 0 < e) :
    CellForm none (cutJet (ramp e) v) := by
  have hs : ContDiff ℝ 1 (transverse (ramp e)) :=
    ((ramp_reg _).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_snd
  have ha : Allowed none (transverse (ramp e)) := trivial
  have hp : BoundedField (transverse (ramp e)) := ⟨1,fun _ _ => ramp_abs _ _⟩
  obtain ⟨K,_,hK⟩ := ramp_bound
  have hd : BoundedField (transverse (deriv (ramp e))) := ⟨K/e,fun _ _ => hK e he _⟩
  have hx := (Multiplier.x hs ha hp (by rw [dx_transverse]; exact bounded_const 0)).mul hv.pair.1
  rw [dx_transverse,zero_mul,zero_add] at hx
  refine form_of_pair hx ((Multiplier.y hs ha hp hd).mul hv.pair.2) ?_
  change L2Cell _ (normalWeight * (transverse (ramp e) * v.1))
  rw [mul_left_comm]
  exact hp.l2_mul hs.continuous (confined_iff.mp hv.2.1).2

lemma plane_flux (hu : Matched U) (hf : StrongMode none U 0 f)
    (hv : CellForm none v) (n : ℕ) :
    (∫ p in Ends.H, cross U (jet f) v p * ramp (rate n) p.2) =
      -(∫ p in slab 1, Ends.mult (v.1*dy f) (low (rate n)) p) := by
  have he := rate_pos n
  have hi := hf.form.qpair hv hu
  have h1 : Integrable (fun p => cross U (jet f) v p * ramp (rate n) p.2) := by
    have hi' : Integrable (cross U (jet f) v) := by simpa [IntegrableOn,region] using hi
    exact hi'.mul_bdd (c:=1) ((ramp_reg _).continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => ramp_abs _ _)
  obtain ⟨_,a,_⟩ := thin 1
  have h2 : Integrable (Ends.mult (v.1*dy f) (low (rate n))) := by
    have hj : Integrable (v.1*dy f) := by
      simpa only [jet,region,Measure.restrict_univ] using
        hv.l2.integrable_mul hf.form.2.1.1.2.2
    simp only [show Ends.mult (v.1*dy f) (low (rate n)) = _ from funext (mult_val _ _)]
    exact hj.mul_bdd ((a.cont _).comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun _ => a.bdd _ he _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_),← add_eq_zero_iff_eq_neg,
    ← integral_add h1 h2]
  · have hz := hf.energy_left (ramp_form hv he)
    rw [energy,region,Measure.restrict_univ,zero_mul] at hz
    apply Eq.trans _ hz
    apply integral_congr_ae
    filter_upwards with p
    simp only [mult_val,low,cross,jet,cutJet,Pi.mul_apply,Pi.add_apply,transverse]
    ring
  · have hx : p.2 ≤ 0 ∨ rate n ≤ p.2 := by
      by_cases h : p.2 ≤ 0
      · exact Or.inl h
      exact Or.inr ((rate_le n).trans (le_of_not_gt fun hh => hp ⟨lt_of_not_ge h,hh⟩))
    rw [mult_val,low,rampD_off he hx,mul_zero]
  · have hx : p.2 ≤ 0 := not_lt.mp hp
    rw [ramp_left he (show p.2 ≤ rate n / 4 by linarith only [hx,he]),mul_zero]

end Tangential.HalfGap

