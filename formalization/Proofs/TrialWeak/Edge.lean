module
public import Proofs.TrialWeak.Cut

/-! Uniform control of the boundary term for Neumann modes. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Ends

lemma open_measure : volume.restrict box = volume.restrict sqr := by
  have h : (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1) = volume.restrict seg :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  unfold box sqr
  change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
  rw [← Measure.prod_restrict,← Measure.prod_restrict,h]

lemma inside : ∀ᵐ x ∂volume.restrict sqr, x ∈ box := by
  rw [← open_measure]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

lemma square_l2 {f : Field} (h : Continuous f) : Wall.L sqr f :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr (int (h.pow 2))

lemma square_l1 {f : Field} (h : Wall.L sqr f) : IntegrableOn f sqr := by
  have : IsFiniteMeasure (volume.restrict sqr) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact Rect.compact.measure_lt_top⟩
  exact h.integrable (by norm_num)

lemma cut_cost {ε x u K B : ℝ} (he : 0 < ε) (hk : 0 < K) (hb : 0 ≤ B)
    (hd : ∀ y, |deriv (ramp ε) y| ≤ K/ε)
    (hu : |u| ≤ B*x) : |u * deriv (ramp ε) x| ≤ B*K := by
  rcases le_total ε x with h|h
  · rw [rampD_off he (.inr h),mul_zero,abs_zero]; positivity
  rw [abs_mul]
  exact (mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left h hb)) (hd _) (abs_nonneg _)
    (mul_nonneg hb he.le)).trans_eq (by field_simp)

lemma cut_cost_both {ε x u K B : ℝ} (he : 0 < ε) (hk : 0 < K) (hb : 0 ≤ B)
    (hd : ∀ y, |deriv (ramp ε) y| ≤ K/ε) (hu : |u| ≤ B*x) (hv : |u| ≤ B*(1-x)) :
    |u * deriv (cut ε) x| ≤ B*K + B*K := by
  rw [cut_deriv,mul_sub,← mul_assoc,mul_left_comm u]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ramp_abs ..)).trans
      (cut_cost he hk hb hd hu)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_abs ..)).trans
    (cut_cost he hk hb hd hv)

lemma e_smooth (i : Idx) : ContDiff ℝ ∞ (e i) := by unfold e C; fun_prop

lemma e_edge (i : Idx) (p : Pt) (t : ℝ) :
    |dx (e i) p - dx (e i) (t,p.2)| ≤ (i.1:ℝ)^2*π^2 * |p.1-t| := by
  refine line_dist_le (h:=fun x => dx (dx (e i)) (x,p.2))
    (g:=fun x => dx (e i) (x,p.2))
    (fun x => slice_x (diff_dx (smooth i)) (x,p.2)) (fun x => ?_) p.1 t
  rw [e_xx,Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [e,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)

lemma flux_bound (i : Idx) :
    ∃ B : ℝ, ∀ n, ∀ p ∈ box, |dx (e i) p * deriv (cut (rate n)) p.1 * cut (rate n) p.2| ≤ B := by
  obtain ⟨K,hK,hd⟩ := ramp_bound
  refine ⟨(i.1:ℝ)^2*π^2*K + (i.1:ℝ)^2*π^2*K,fun n p hp => ?_⟩
  have h₁ := e_edge i p 0
  have h₂ := e_edge i p 1
  rw [show dx (e i) (0,p.2) = 0 by simp [e_dx],sub_zero,sub_zero,abs_of_pos hp.1.1] at h₁
  rw [show dx (e i) (1,p.2) = 0 by simp [e_dx,sin_nat_mul_pi],sub_zero,
    abs_sub_comm,abs_of_pos (sub_pos.mpr hp.1.2)] at h₂
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cut_bound ..)).trans
    (cut_cost_both (rate_pos n) hK (by positivity) (hd _ (rate_pos n)) h₁ h₂)

end Tangential.TrialWeak
