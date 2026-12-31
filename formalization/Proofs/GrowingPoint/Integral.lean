module
public import Proofs.GrowingExclude.Exclusion
public import Proofs.Embedding.Uniform

/-! Calculus of moving L² estimates, including nonnegative upper bounds modulo an integrable Laplacian. -/
@[expose] public noncomputable section
namespace Tangential.GrowingPoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE MovingTest

def IntegralBound (ν : ℝ) (F : ℝ → Field) :=
  (∀ t, Integrable (F t)) ∧ ∃ C > 0, ∀ t, (∫ x, F t x) ≤ C*exp (ν*|t|)^2

def square (F : ℝ → Field) (t : ℝ) : Field := fun x => F t x^2

variable {ν a : ℝ} {F G : ℝ → Field}

lemma IntegralBound.add (h : IntegralBound ν F) (k : IntegralBound ν G) :
    IntegralBound ν (F+G) := by
  obtain ⟨hi,C,hC,hb⟩ := h
  obtain ⟨hj,D,hD,hd⟩ := k
  refine ⟨fun t => (hi t).add (hj t),C+D,by positivity,fun t => ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi t) (hj t),add_mul]
  exact add_le_add (hb t) (hd t)

lemma IntegralBound.scale (h : IntegralBound ν F) (ha : 0 < a) :
    IntegralBound ν (a • F) := by
  obtain ⟨hi,C,hC,hb⟩ := h
  refine ⟨fun t => (hi t).const_mul _,a*C,by positivity,fun t => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb t) ha.le

lemma IntegralBound.lower (h : IntegralBound ν F)
    (hc : ∀ t, Continuous (G t)) (hp : ∀ t x, 0 ≤ G t x) (he : ∀ t x, G t x ≤ F t x) :
    IntegralBound ν G := by
  obtain ⟨hi,C,hC,hb⟩ := h
  have hg (t) : Integrable (G t) := (hi t).mono' (hc t).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hp t x)]; exact he _ _)
  exact ⟨hg,C,hC,fun t => (integral_mono (hg t) (hi t) (he t)).trans (hb t)⟩

lemma lap_zero {f : Field} (hf : ContDiff ℝ 2 f)
    (hi : Integrable f) (hl : Integrable (lap f)) : (∫ x, lap f x) = 0 := by
  have h1 := tensor_limit (t:=none) hl.integrableOn cutoff_lim (cutoffZ_lim none)
  have h2 := (tensor_limit (t:=none) hi.integrableOn cutoff_second_lim (cutoffZ_lim none)).add
    (tensor_limit (t:=none) hi.integrableOn cutoff_lim (cutoffZ_second_lim none))
  simp only [region,Measure.restrict_univ,mul_zero,mul_one,add_zero] at h1 h2
  have he (n) := lap_test (t:=none) hf trivial (cutoff_compact n) (cutoffZ_test none n)
  simp only [region,Measure.restrict_univ] at he
  exact tendsto_nhds_unique (h1.congr he) h2

lemma IntegralBound.lap (hg : IntegralBound ν G) (hc : ∀ t, Continuous (G t))
    (hf : ∀ t, ContDiff ℝ 2 (F t)) (hi : ∀ t, Integrable (F t))
    (hp : ∀ t x, 0 ≤ Tangential.lap (F t) x + G t x) :
    IntegralBound ν (fun t => Tangential.lap (F t) + G t) := by
  obtain ⟨hj,C,hC,hb⟩ := hg
  have hk (t) := lap_integrable (t:=none) (hf t) trivial (hi t).integrableOn (hc t)
    (hj t).integrableOn (hp t)
  simp only [region,integrableOn_univ] at hk
  refine ⟨hk,C,hC,fun t => ?_⟩
  have hl : Integrable (Tangential.lap (F t)) := by
    simpa using (hk t).sub (hj t)
  simp only [Pi.add_apply]
  rw [integral_add hl (hj t),lap_zero (hf t) (hi t) hl,zero_add]
  exact hb t

lemma IntegralBound.sum_sq (h : IntegralBound ν (square F)) (k : IntegralBound ν (square G))
    (hf : ∀ t, Continuous (F t)) (hg : ∀ t, Continuous (G t)) :
    IntegralBound ν (square (F+G)) := by
  refine ((h.add k).scale (show (0:ℝ) < 2 by norm_num)).lower
    (fun t => ((hf t).add (hg t)).pow 2) (fun _ _ => sq_nonneg _) (fun t x => ?_)
  simp only [Pi.smul_apply,Pi.add_apply,square,smul_eq_mul]
  nlinarith only [sq_nonneg (F t x - G t x)]

end Tangential.GrowingPoint

