module
public import Proofs.Quantization.Roots

/-! Comparison of the realized phase integral with its leading value. -/
@[expose] public noncomputable section
namespace Tangential.Approximation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Quantized Wall
variable {g : Geometry} {c : Cells} {p : Approximation} {b : Waves} {L P h a C : ℝ}

variable {F A : ℝ → Field} {T : Line}

lemma SmoothFamily.speed_smooth (hs : p.SmoothFamily L g) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, ∀ I ∈ Icc 0 L,
      ContDiff ℝ ∞ (fun y => p.speed h ρ y I) ∧
      Function.Periodic (fun y => p.speed h ρ y I) g.ell := by
  filter_upwards [small_iff.mp hs.2.2] with h hs ρ hr I hi
  have hm (y : ℝ) : (ρ,y,I) ∈ kRange L := ⟨hr,hi⟩
  refine ⟨contDiff_iff_contDiffAt.mpr (fun y => ?_),fun y => (hs.2.1 _ (hm y)).2⟩
  exact (hs.2.1 _ (hm y)).1.comp (f:=fun t => (h,ρ,t,I)) y (by fun_prop)

lemma Realization.phase_error (hs : p.Realization g c A L) (hg : g.Admissible)
    (hc : ActionData c F T) (hl : L < g.Imax c) :
    Estimate fun C h => ∀ I ∈ Icc 0 L, |p.Dh g h I - g.D₀ c I| ≤ C*h := by
  obtain ⟨C,hC,ht⟩ := hs.2.2.2.2.1 0
  refine ⟨C*g.ell,mul_pos hC hg.length,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp ht,hs.1.speed_smooth] with h ht hf I hi
  have h₁ := (hf 1 (right_mem_Icc.mpr zero_le_one) I hi).1.continuous
  have h₂ : ContinuousOn (fun y => g.K₀ c y I) (Icc 0 g.ell) := fun y hy =>
    (hg.K_cont_at ((hg.analytic_range hc ⟨hi.1,hi.2.trans_lt hl⟩).self_of_nhds
      y hy)).continuousWithinAt
  have h₃ : IntervalIntegrable (fun y => g.K₀ c y I) volume 0 g.ell :=
    (show ContinuousOn _ (uIcc 0 g.ell) by rw [uIcc_of_le hg.length.le]; exact h₂).intervalIntegrable
  rw [Dh,Dpath,Geometry.D₀,← intervalIntegral.integral_sub (h₁.intervalIntegrable ..) h₃,
      ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*h) ?_).trans ?_
  · intro y _
    simpa only [norm_iteratedFDeriv_zero,freq] using ht y I hi
  · rw [sub_zero,abs_of_pos hg.length]
    exact le_of_eq (by ring)

lemma Realization.phase_zero (hs : p.Realization g c A L) (hg : g.Admissible)
    (hc : ActionData c F T) (hl : L ∈ Ioo 0 (g.Imax c)) :
    Estimate fun C h => |p.Dh g h 0 - g.D c| ≤ C*h := by
  obtain ⟨C,hC,hs⟩ := hs.phase_error hg hc hl.2
  refine ⟨C,hC,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp hs] with h hh
  rw [← Geometry.Admissible.D_zero hc]
  exact hh 0 (left_mem_Icc.mpr hl.1.le)

end Tangential.Approximation
