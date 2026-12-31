module
public import Proofs.SectionCut.Rapid

/-! Convergence of cut normal lengths at the central section under a common exponential tail. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

open SmoothLimit
variable {F : Solutions} {r : Field} {h : Steps} {a : ℝ}

lemma trim_abs (x) : |trim x| ≤ 1 := by
  have hh (z) : ramp 1 z ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  rw [trim,patch,abs_le]
  constructor <;> linarith [(hh x).1,(hh x).2,(hh (x+1)).1,(hh (x+1)).2]

lemma cut_limit (hh : Tendsto h atTop (𝓝 0)) (hl : Points F r) :
    Points (fun n => cut (h n) (F n)) r := by
  intro p
  have ht := hh.sqrt.mul_const p.1
  rw [Real.sqrt_zero,zero_mul] at ht
  have he := ((trim_reg.smooth.continuous.tendsto _).comp ht).mul (hl p)
  rw [trim_one,one_mul] at he
  exact he

lemma mass_limit (ha : 0 < a) (hf : Control (-a) F) (hh : Tendsto h atTop (𝓝 0))
    (hl : Points F r) (hu : ∀ z, proj r r z = 1) :
    Tendsto (fun n => size (cut (h n) (F n)) 0) atTop (𝓝 1) := by
  let G n := cut (h n) (F n)
  obtain ⟨C,hC,hb⟩ := (hf 0).2
  have hk n : Continuous (G n) := (trim_reg.smooth.continuous.comp
    (continuous_const.mul continuous_fst)).mul (hf.smooth n).continuous
  have hu' : sectionSq r 0 = 1 := hu 0
  have ht : Tendsto (fun n => sectionSq (G n) 0) atTop (𝓝 (sectionSq r 0)) := by
    simp only [sectionSq,sectionInt,Pi.mul_apply]
    apply tendsto_integral_of_dominated_convergence _
      (fun n => ((hk n).mul (hk n) |>.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable)
      (((exp_abs_int ha).const_mul C).mul_const C) _
      (Eventually.of_forall fun s => (cut_limit hh hl (s,0)).mul (cut_limit hh hl (s,0)))
    intro n
    filter_upwards with s
    have hv : |G n (s,0)| ≤ C*exp (-a*|s|) := by
      rw [show G n (s,0) = trim (√(h n)*s) * F n (s,0) from rfl,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (trim_abs _)).trans (hb n (s,0))
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (abs_nonneg s))
    simp only [Real.norm_eq_abs,Function.comp_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul hv (hv.trans (mul_le_of_le_one_right hC.le he)) (abs_nonneg _) (by positivity)
  rw [hu'] at ht
  simpa only [Real.sqrt_one] using! ht.sqrt

end Tangential.SectionCut
