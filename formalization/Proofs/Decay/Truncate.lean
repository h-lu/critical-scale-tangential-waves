module
public import Proofs.Decay.Distance

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Arc

lemma cutoff_integral (b : ContDiffBump (0:ℝ)) :
    ContDiff ℝ ∞ (length b) ∧ (∀ t, HasDerivAt (length b) (b t) t) ∧
    ∀ t, min b.rIn |t| ≤ |length b t| ∧ |length b t| ≤ |t| := by
  have hd := length_der b.continuous
  have hm : Monotone (length b) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv];exact b.nonneg)
  have hv (t) := (hasDerivAt_id' t).sub (hd t)
  have hn : Monotone (fun s => s - length b s) :=
    monotone_of_deriv_nonneg (fun t => (hv t).differentiableAt) (fun t => by
      change 0 ≤ deriv (id - length b) t
      erw [(hv t).deriv]
      exact sub_nonneg.mpr b.le_one)
  have hu (t : ℝ) (ht : |t| ≤ b.rIn) : length b t = t := by
    have he : EqOn b (fun _ => 1) (uIcc 0 t) := by
      intro x hx
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      have hr := b.rIn_pos
      exact ⟨(le_min (neg_nonpos.mpr hr.le) (abs_le.mp ht).1).trans hx.1,
        hx.2.trans (max_le hr.le (abs_le.mp ht).2)⟩
    rw [length,intervalIntegral.integral_congr he,intervalIntegral.integral_const]
    simp
  refine ⟨length_smooth b.contDiff,hd,fun t => ?_⟩
  by_cases h : |t| ≤ b.rIn
  · rw [hu _ h];exact ⟨min_le_right ..,le_rfl⟩
  rcases le_total 0 t with ht|ht
  · have hs := hn ht
    have hr := hm ht
    simp only [length_zero,sub_zero,sub_nonneg] at hs hr
    rw [abs_of_nonneg ht] at h ⊢
    rw [abs_of_nonneg hr]
    have he := hm (le_of_not_ge h)
    rw [hu _ (le_of_eq (abs_of_pos b.rIn_pos))] at he
    exact ⟨(min_le_left ..).trans he,hs⟩
  have hs := hn ht
  have hr := hm ht
  simp only [length_zero,sub_zero,sub_nonpos] at hs hr
  rw [abs_of_nonpos ht] at h ⊢
  rw [abs_of_nonpos hr]
  have he := hm (show t ≤ -b.rIn from by linarith)
  rw [hu (-b.rIn) (by rw [abs_neg,abs_of_pos b.rIn_pos])] at he
  exact ⟨(min_le_left ..).trans (by linarith only [he]),neg_le_neg hs⟩

end Tangential.Wall.Decay
