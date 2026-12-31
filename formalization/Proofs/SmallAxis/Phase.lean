module
public import Proofs.SmallAxis.Chord

/-! A nondegenerate limiting harmonic after reducing arbitrary moving phases to a fixed period. -/
@[expose] public noncomputable section
namespace Tangential.SmallAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates GrowingFlux
open Galerkin

variable {c : Cells} {L : ℝ}

def tone (L y : ℝ) : Line := fun z => Angle.q L 1 (z+y)

lemma smooth (L y : ℝ) : ContDiff ℝ ∞ (tone L y) :=
  ((Angle.raw_smooth (T:=L) 1).div_const _).comp (contDiff_id.add contDiff_const)

lemma simple (hL : 0 < L) (y : ℝ) :
    deriv (tone L y) 0 ≠ 0 ∨ deriv (deriv (tone L y)) 0 ≠ 0 := by
  have hs : 0 < Angle.scale L 1 := by
    simp only [Angle.scale,one_ne_zero,ite_false]; positivity
  have hf : 0 < Angle.freq L 1 := by
    simp only [Angle.freq,Int.cast_one,mul_one]; exact div_pos tau_pos hL
  have hd (z : ℝ) : deriv (tone L y) z =
      -(Angle.s L 1 (z+y)) * Angle.freq L 1 / Angle.scale L 1 := by
    have hh := (((Angle.c_der (T:=L) 1 (z+y)).comp z ((hasDerivAt_id' z).add_const y)).div_const
      (Angle.scale L 1)).deriv
    unfold tone Angle.q Angle.raw
    rw [ite_eq_left (by decide : (0:ℤ) ≤ 1)]
    simpa only [Function.comp_def,mul_one] using hh
  have h2 := ((((Angle.s_der (T:=L) 1 (0+y)).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const y)).neg.mul_const
    (Angle.freq L 1)).div_const (Angle.scale L 1)).deriv
  rw [funext hd]
  simp only [Function.comp_def,Pi.neg_apply,mul_one] at h2
  rw [h2]
  have hn : Angle.s L 1 (0+y) ≠ 0 ∨ Angle.c L 1 (0+y) ≠ 0 := by
    by_contra! hx
    have h := sin_sq_add_cos_sq (Angle.freq L 1*(0+y))
    unfold Angle.s Angle.c at hx
    rw [hx.1,hx.2] at h
    norm_num at h
  rcases hn with hn|hn
  · exact .inl (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) hf.ne') hs.ne')
  exact .inr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn hf.ne')) hf.ne') hs.ne')

lemma reduce (hL : 0 < L) (z : ℝ) :
    ∃ y ∈ Icc 0 L, ∀ f, Period f L → shift f z = shift f y := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hL z 0
  rw [zsmul_eq_mul,zero_add] at hm
  refine ⟨_,Ico_subset_Icc_self hm,fun f hf => ?_⟩
  have he := shift_add f (z-m*L) (m*L)
  rw [sub_add_cancel,hf.int_mul m] at he
  exact he

lemma harmonic {b : Galerkin.Frame c c.LStar} {u : ℕ → H c.LStar}
    (hu : Tendsto u atTop (𝓝 (b.tone 1))) {r y : ℕ → ℝ} {z₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 z₀)) (s z : ℝ) :
    Tendsto (fun n => b.B (u n) (s,r n*z+y n)) atTop
      (𝓝 (tone c.LStar z₀ z * c.φ s)) := by
  have ht := (b.B.continuous.continuousAt.tendsto.comp hu).eval
    ((tendsto_const_nhds (x:=s)).prodMk_nhds ((hr.mul_const z).add hy))
  simp only [Function.comp_apply,one_mul] at ht
  rw [b.tone_B] at ht
  rw [mul_comm]
  exact ht

end Tangential.SmallAxis

