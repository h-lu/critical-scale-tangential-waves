module
public import Proofs.TrialBound.Residual

/-! The exact positive-strip norm and its square-period normalization. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Spectral
variable {f X Y : Field}

lemma restriction (f : Field) :
    sqMass Trials.strip (physical 1 f) = sqMass TrialWeak.window (physical 1 f) := by
  let S : Set Pt := {p | |p.1| ≤ 9}
  have hm : MeasurableSet S := measurableSet_le measurable_fst.abs measurable_const
  have he : S ∩ Trials.strip = Ioc (0:ℝ) 9 ×ˢ Ioo (0:ℝ) π := by
    ext p
    change (|p.1| ≤ 9 ∧ 0 < p.1 ∧ p.2 ∈ Ioo (0:ℝ) π) ↔
      (0 < p.1 ∧ p.1 ≤ 9) ∧ p.2 ∈ Ioo (0:ℝ) π
    rw [abs_le]
    grind
  have hv : (volume : Measure Pt).restrict (Ioc (0:ℝ) 9 ×ˢ Ioo (0:ℝ) π) =
      volume.restrict TrialWeak.window := by
    change (volume.prod volume).restrict _ =
      (volume.prod volume).restrict (Ioo (0:ℝ) 9 ×ˢ Ioo (0:ℝ) π)
    rw [← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=9))]
  have ht (p) (hp : p ∉ S) : physical 1 f p ^ 2 = 0 := by
    rw [physical_zero _ _ _ (lt_of_not_ge hp)]
    norm_num
  rw [sqMass,sqMass,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ:=volume.restrict Trials.strip) ht,Measure.restrict_restrict hm,he,hv]

lemma trial_sq (f : Field) :
    Trials.N f ^ 2 = sqMass Trials.strip f / π :=
  Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) pi_pos.le)

lemma trial_square (f : Field) :
    Trials.N (physical 1 f)^2 = 9 * Rect.M (onSquare f) (onSquare f) := by
  have he : Rect.M (onSquare f) (onSquare f) =
      Rect.J (TrialWeak.scaled (fun p => physical 1 f p ^ 2)) := by
    refine setIntegral_congr_fun Rect.meas fun p hp => ?_
    have hx := (congrFun (TrialWeak.scaled_pull _) p).trans (Rect.pull_phys one_pos hp f)
    change (onSquare f * onSquare f) p = TrialWeak.scaled (physical 1 f) p ^ 2
    rw [hx,Pi.mul_apply,sq]
    rfl
  rw [trial_sq,restriction,he,TrialWeak.avg_scaled,sqMass]
  ring

lemma trial_avg (hf : Continuous f) (he : mirror f) :
    Trials.N (physical 1 f)^2 = 9 * avg (fun p => f p ^ 2) := by
  have hh := avg_onSquare (hf.mul hf) (he.mul he) 0 0
  unfold wave at hh
  simp only [Rect.M,Rect.J,Pi.mul_apply,onSquare,Rect.e,Rect.C,Nat.cast_zero,
    zero_mul,add_zero,cos_zero,mul_one,one_mul] at hh
  rw [trial_square]
  simp only [sq,Rect.M,Rect.J,onSquare,Pi.mul_apply]
  rw [hh]

lemma mirror_y (h : Modes f X Y) : mirror Y := by
  have hd := h.smooth.differentiable (by decide)
  have hx : mirror (dy (dy f)) := by
    refine mirror.of_even ?_ ?_
    · exact (h.per.dy hd).dy (diff_dy h.smooth)
    have hh := h.axial.odd hd
    intro s z
    have he : (fun y => dy f (s,-y)) = -(fun y => dy f (s,y)) := funext (hh s)
    have hy := deriv_comp_neg (fun t => dy f (s,t)) z
    rw [he,deriv.neg] at hy
    exact neg_injective hy.symm
  rw [h.yy] at hx
  exact fun s z => neg_injective (hx s z)

lemma mirror_x (h : Modes f X Y) : mirror X := by
  have hx {g : Field} (hg : mirror g) : mirror (dx g) := by
    intro x y
    unfold dx
    rw [show (fun s => g (s,tau-y)) = (fun s => g (s,y)) from funext fun s => hg s y]
  have hh := hx (hx (mirror.of_even h.per h.axial))
  rw [h.xx] at hh
  intro s z
  exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 pi_pos.ne')) (hh s z)

lemma mirror_R (h : Modes f X Y) (V : Line) (k : ℝ) : mirror (exactR V k f X Y) := by
  intro s z
  simp only [exactR,mirror_x h s z,mirror_y h s z,mirror.of_even h.per h.axial s z]

end Tangential.Certificate.TrialBound
