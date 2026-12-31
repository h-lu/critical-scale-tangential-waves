module
public import Proofs.AxisLimit.Normalize

/-! Continuity of the divided generator and its derivative as a zero moves into the observed section. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

structure Near (g : ℕ → Field) (φ : Line) : Prop where
  reg : ∀ n, ContDiff ℝ ∞ (g n)
  limit : ∀ (s : ℝ) (z : ℕ → ℝ), Tendsto z atTop (𝓝 0) →
    Tendsto (fun n => g n (s,z n)) atTop (𝓝 (φ s))
  bound : ∃ C > 0, ∀ n s z, |z| ≤ 1 → |g n (s,z)| ≤ C*exp (-1*|s|)

variable {g : ℕ → Field} {φ : Line} {r : ℕ → ℝ}

lemma Near.trace (h : Near g φ) : Trace g φ := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨fun n => (h.reg n).continuous,fun s => h.limit s _ tendsto_const_nhds,
    C,hC,Eventually.of_forall fun n s => hb _ _ _ (by simp)⟩

lemma avg_bound {k : ℕ} {s z t C : ℝ} {f : Field} (ht : t ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ 1)
    (hb : ∀ y, |y| ≤ 1 → |f (s,y)| ≤ C) :
    ‖t^k * f (s,z+t*(0-z))‖ ≤ C := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht.1 k)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hb _ ?_)
  rw [show z+t*(0-z) = (1-t)*z by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans hz

def factor (k : ℕ) := ∫ t in Ioc (0:ℝ) 1, t^k

lemma Near.average (h : Near g φ) (hr : Tendsto r atTop (𝓝 0)) (k : ℕ) :
    Trace (fun n => Deformation.average (r n) k (g n)) (factor k • φ) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  have he : ∀ᶠ n in atTop, |r n| ≤ 1 :=
    hr.abs.eventually (ge_mem_nhds (by simp))
  refine ⟨fun n => (average_smooth _ _ (h.reg n)).continuous,fun s => ?_,C,hC,?_⟩
  · simp only [Deformation.average,intervalIntegral.integral_of_le zero_le_one,
      factor,Pi.smul_apply,smul_eq_mul,← integral_mul_const]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_const (C*exp (-1*|s|))) ?_
    · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable
        ((continuous_id'.pow k).mul ((h.reg n).continuous.comp ?_))
      fun_prop
    · filter_upwards [he] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact avg_bound ht hn (hb n s)
    filter_upwards with t
    refine (h.limit s _ ?_).const_mul _
    simpa only [sub_zero,mul_zero,add_zero] using
      hr.add ((tendsto_const_nhds (x:=(0:ℝ)) |>.sub hr).const_mul t)
  filter_upwards [he] with n hn s
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*exp (-1*|s|))
    ?_).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  exact avg_bound ht hn (hb n s)

lemma factor_zero : factor 0 = 1 := by simp [factor]

lemma Near.divided {f : ℕ → Field} (h : Near (fun n => dy (f n)) φ)
    (hr : Tendsto r atTop (𝓝 0)) :
    Trace (fun n => Deformation.divided (f n) (r n)) φ := by
  have hh := h.average hr 0
  rw [factor_zero,one_smul] at hh
  exact hh

end Tangential.AxisLimit

