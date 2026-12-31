module
public import Proofs.SmoothLimit.Agreement

/-! Smooth constants and affine coordinate maps for rescaled charts. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

variable {a : Steps} {l : ℝ} {F : ℕ → Field} {f : Field}

def flat (a : Steps) : ℕ → Field := fun n _ => a n

lemma val_flat (ha : Tendsto a atTop (𝓝 l)) : Limited (flat a) := by
  intro K _
  refine ⟨|l|+1,by positivity,?_⟩
  filter_upwards [ha.abs.eventually (ge_mem_nhds (lt_add_one _))] with n hn _ _ using hn

lemma zero : Bounded 0 := by
  intro k
  induction k with
  | zero => exact ⟨fun n => contDiff_const,val_flat (a:=fun _ => 0) tendsto_const_nhds⟩
  | succ k ih =>
    refine ⟨ih,?_,?_⟩
    · simpa only [Pi.zero_apply,dx_zero] using! ih
    · simpa only [Pi.zero_apply,dy_zero] using! ih

lemma constant (ha : Tendsto a atTop (𝓝 l)) : Bounded (flat a) := by
  intro k
  induction k with
  | zero => exact ⟨fun n => contDiff_const,val_flat ha⟩
  | succ k ih =>
    refine ⟨ih,?_,?_⟩
    · have he : (fun n => dx (flat a n)) = 0 := by ext; simp [flat,dx]
      rw [he]; exact zero k
    have he : (fun n => dy (flat a n)) = 0 := by ext; simp [flat,dy]
    rw [he]; exact zero k

lemma fixed_val (hf : Continuous f) : Limited (fun _ => f) := by
  intro K hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C|+1,by positivity,Eventually.of_forall fun _ p hp => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC p hp).trans ((le_abs_self _).trans (lt_add_one _).le)

lemma build (hr : ∀ n, ContDiff ℝ ∞ (F n)) (h : Limited F)
    (hx : Bounded (fun n => dx (F n))) (hy : Bounded (fun n => dy (F n))) : Bounded F := by
  intro k
  induction k with
  | zero => exact ⟨hr,h⟩
  | succ k ih => exact ⟨ih,hx k,hy k⟩

lemma fixed (hf : ContDiff ℝ ∞ f) : Bounded (fun _ => f) := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨fun _ => hf,fixed_val hf.continuous⟩
  | succ k ih => exact ⟨ih hf,ih (dx_smooth hf),ih (dy_smooth hf)⟩

lemma Bounded.scale (h : Bounded F) (ha : Tendsto a atTop (𝓝 l)) :
    Bounded (fun n => a n • F n) := (constant ha).mul h

end Tangential.SmoothLimit

