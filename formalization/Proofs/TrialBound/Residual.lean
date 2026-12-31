module
public import Proofs.TrialBound.Mean

/-! Uniform residual with the half-strip normalization and strict margin. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Finset
variable {v : Panel} {δ j a t : ℝ} {B : ℕ → ℤ}

def Tight (v : Panel) (δ : ℝ) := ∃ B : ℕ → ℤ,
  (∀ i < 7, v.check i (B i) = true) ∧ (totalBound (major B) 7:ℝ) ≤ 600000000*δ^2

lemma tighten {d J z : ℤ} (hp : v.Passed d J z B)
    (h : totalBound (major B) 7 ≤ 6000000*d^2) : Tight v (d/10) := by
  refine ⟨B,hp.moment,?_⟩
  rify at h
  linarith only [h]

lemma improved (h : v.Legal δ j a) (hc : Tight v δ) (ht : |t| ≤ 1) :
    avg (fun p => v.R t p^2) ≤ (6/10000*δ^2)^2 := by
  obtain ⟨B,hB,hs⟩ := hc
  have hp := rms_poly ht v.part (h.shape.cont (freq v.hi v.lo)) 7
  have hh := sum_le_sum (s:=range 7) (fun i hi => rms_bound h.shape i (hB i (mem_range.mp hi)))
  have he : (fun p => poly 7 (fun i => v.part i p) t) = (D:ℝ)^2 • v.R t := by
    ext p
    exact v.expand h.dim.le t p
  rw [he,rms_mul,abs_of_nonneg (sq_nonneg _)] at hp
  rw [← sum_div,← sum_mul,← Int.cast_sum,← total_eq] at hh
  have hd : (0:ℝ) < D := by rw [D_cast]; positivity
  have hu : rms (v.R t) ≤ 6/10000*δ^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    exact (hp.trans hh).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (sq_nonneg (D:ℝ))) (by positivity : (0:ℝ) ≤ 10^12)).trans_eq (by ring))
  rw [← rms_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2

theorem strict_error {V : Line} (hv : IsUpper V) (h : v.Legal δ j a)
    (hc : Tight v δ) (ht : |t| ≤ 1) :
    9 * avg (fun p => v.trueR V t p^2) < (δ^2/400)^2 := by
  let g : Field := fun p => 4/3 * (v.R t p ^ 2)
  let u : Field := fun _ => 4*(4/10^7)^2
  have hg : Continuous g := continuous_const.mul ((v.R_cont t).pow 2)
  have hu : Continuous u := continuous_const
  have he := avg_le (f:=fun p => v.trueR V t p ^ 2) ((v.trueR_cont hv t).pow 2) (hg.add hu)
    (fun p hp => Panel.error_square (h.exact_error hv ht p hp))
  rw [avg_add hg hu,avg_line (f:=fun _ => 4*(4/10^7)^2) continuous_const] at he
  unfold g at he
  rw [avg_const,intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he,improved h hc ht,pow_le_pow_left₀ (by norm_num) h.gap 4]

end Tangential.Certificate.TrialBound
