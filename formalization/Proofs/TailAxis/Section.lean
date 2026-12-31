module
public import Proofs.TailAxis.Compact

/-! Normal projections pass to the limit with the original growth exponent. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

structure Limit (ν : ℝ) (F : ℕ → Field) (f : Field) : Prop where
  cont : Continuous f
  seq : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (f p))
  smooth : ∀ n, Continuous (F n)
  tilt : Tilted ν F

variable {ν : ℝ} {F : ℕ → Field} {f : Field} {φ : Line}

lemma envelope (h : Tilted ν F) :
    ∃ C > 0, ∀ n s z, |F n (s,z)| ≤ C * exp (ν*|z|) := by
  obtain ⟨C,hC,hb⟩ := h 1 one_pos
  exact ⟨C,hC,fun n s z => (hb n (s,z)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (add_le_of_nonpos_left (by simp))) hC.le)⟩

lemma Limit.section (h : Limit ν F f) (z : ℝ) :
    Continuous (fun s => f (s,z)) ∧ MemLp (fun s => f (s,z)) 2 := by
  obtain ⟨C,hC,hb⟩ := tilt_local h.tilt z
  have hc := h.cont.comp (continuous_id'.prodMk (continuous_const (y:=z)))
  exact ⟨hc,Tail.mem hc hC (fun s =>
    le_of_tendsto' (h.seq (s,z)).abs (fun n => hb n s z (by simp)))⟩

lemma Limit.proj (h : Limit ν F f) (hi : Integrable φ) (z : ℝ) :
    Tendsto (fun n => Tail.proj φ (F n) z) atTop (𝓝 (Tail.proj φ f z)) := by
  obtain ⟨C,_,hb⟩ := envelope h.tilt
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (((h.smooth n).comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)) (hi.abs.const_mul (C*exp (ν*|z|))) (fun n =>
        Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => (h.seq (s,z)).mul_const _)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb n s z) (abs_nonneg _)

lemma Limit.estimate (h : Limit ν F f) (hi : Integrable φ) :
    ∃ C : ℝ, ∀ z, |Tail.proj φ f z| ≤ C * exp (ν*|z|) := by
  obtain ⟨C,_,hb⟩ := envelope h.tilt
  refine ⟨C*(∫ s, |φ s|),fun z => ?_⟩
  rw [← Real.norm_eq_abs,mul_right_comm,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul _)
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (le_of_tendsto' (h.seq (s,z)).abs
    (fun n => hb n s z)) (abs_nonneg _)

theorem extract_pair (hν : 0 < ν) (h : Higher (Tilted ν) 2 F) :
    ∃ (a : ℕ → ℕ) (f g : Field), StrictMono a ∧ Limit ν (F ∘ a) f ∧
      Limit ν (fun n => dy (F (a n))) g := by
  obtain ⟨b,f,hb,hf,hl⟩ := extract hν h.1
  obtain ⟨d,g,hd,hg,ht⟩ := extract hν (reindex h.2.2 b)
  have hh := reindex h (b ∘ d)
  exact ⟨b ∘ d,f,g,hb.comp hd,⟨hf,fun p => (hl p).comp hd.tendsto_atTop,
    fun n => (hh.base.1 n).continuous,hh.base.2⟩,
    ⟨hg,ht,fun n => (hh.2.2.base.1 n).continuous,hh.2.2.base.2⟩⟩

end Tangential.TailAxis

