module
public import Proofs.GrowthWeight.Rigidity

/-! Strong convergence at one section from a common normal decay estimate. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

structure Trace (g : ℕ → Field) (φ : Line) : Prop where
  cont : ∀ n, Continuous (g n)
  val : ∀ s, Tendsto (fun n => g n (s,0)) atTop (𝓝 (φ s))
  bound : ∃ C > 0, ∀ᶠ n in atTop, ∀ s, |g n (s,0)| ≤ C * exp (-1*|s|)

variable {g h : ℕ → Field} {φ ψ : Line} {a : ℝ}

lemma Trace.smul (hg : Trace g φ) (a : ℝ) : Trace (fun n => a • g n) (a • φ) := by
  obtain ⟨C,hC,hb⟩ := hg.bound
  refine ⟨fun n => (hg.cont n).const_smul a,fun s => (hg.val s).const_mul a,
    (|a|+1)*C,by positivity,?_⟩
  filter_upwards [hb] with n hn s
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right one_pos.le) (hn s) (abs_nonneg _) (by positivity)

lemma Trace.sub (hg : Trace g φ) (hh : Trace h ψ) :
    Trace (fun n => g n - h n) (φ-ψ) := by
  obtain ⟨C,hC,hb⟩ := hg.bound
  obtain ⟨D,hD,hd⟩ := hh.bound
  refine ⟨fun n => (hg.cont n).sub (hh.cont n),fun s => (hg.val s).sub (hh.val s),
    C+D,by positivity,?_⟩
  filter_upwards [hb,hd] with n hn hm s
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hn s) (hm s))

lemma Trace.norm (hg : Trace g φ) :
    Tendsto (fun n => size (g n) 0) atTop (𝓝 (√(∫ s, φ s ^ 2))) := by
  obtain ⟨C,hC,hb⟩ := hg.bound
  have hi : Tendsto (fun n => ∫ s, g n (s,0)^2) atTop (𝓝 (∫ s, φ s ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n =>
        (((hg.cont n).comp (continuous_id'.prodMk continuous_const)).pow 2).aestronglyMeasurable)
      ?_ (((exp_abs_int one_pos).const_mul C).mul_const C)
      (Eventually.of_forall fun s => (hg.val s).pow 2)
    filter_upwards [hb] with n hn
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_pow,sq]
    exact mul_le_mul (hn s) ((hn s).trans (Tail.unweight hC _)) (abs_nonneg _) (by positivity)
  exact hi.sqrt.congr' (Eventually.of_forall fun n => by rw [← size_sq,sqrt_sq (size_nonneg _ _)])

lemma Trace.zero (hg : Trace g 0) :
    Tendsto (fun n => size (g n) 0) atTop (𝓝 0) := by
  simpa using hg.norm

lemma Trace.mode (hg : Trace g (a • φ)) (hu : (∫ s, φ s ^ 2) = 1) :
    Tendsto (fun n => size (g n) 0) atTop (𝓝 |a|) := by
  simpa only [Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,hu,mul_one,sqrt_sq_eq_abs]
    using hg.norm

end Tangential.AxisLimit

