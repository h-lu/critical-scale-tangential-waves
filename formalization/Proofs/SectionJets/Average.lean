module
public import Proofs.SectionJets.Normalize

/-! Uniform decay on the observed normal line for moving divided differences. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {F : ℕ → Field} {ν : ℝ} {r : ℕ → ℝ}

def Centered (F : ℕ → Field) := ∃ C > 0, ∀ᶠ n in atTop, ∀ s,
  |F n (s,0)| ≤ C * exp (-1*|s|)

lemma central (h : ∀ k, Higher (Tilted ν) k F) : EstimateAt atTop 1 F := by
  intro i j
  obtain ⟨C,hC,hb⟩ := tilt_local ((h (i+j)).mixed (i:=i) (j:=j)) 0
  exact ⟨C,hC,Eventually.of_forall fun n s => hb n s 0 (by simp)⟩

lemma average_central (hr : Tendsto r atTop (𝓝 0)) (k m : ℕ)
    (h : Higher (Tilted ν) m F) :
    Higher Centered m (fun n => Deformation.average (r n) k (F n)) := by
  induction m generalizing k F with
  | zero =>
    refine ⟨fun n => average_smooth _ _ (h.1 n),?_⟩
    obtain ⟨C,hC,hb⟩ := tilt_local h.2 0
    have he : ∀ᶠ n in atTop, |r n| ≤ 1 := hr.abs.eventually (ge_mem_nhds (by simp))
    refine ⟨C,hC,?_⟩
    filter_upwards [he] with n hn s
    rw [← Real.norm_eq_abs]
    unfold Deformation.average
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*exp (-1*|s|))
      ?_).trans (by simp)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact avg_bound ht hn (fun y hy => hb n s y (by simpa using hy))
  | succ m ih =>
    refine ⟨ih k h.1,?_,?_⟩
    · simp only [dx_average _ _ (h.base.1 _)]
      exact ih k h.2.1
    · simp only [dy_average _ _ (h.base.1 _)]
      exact ih (k+1) h.2.2

lemma divided_central (hr : Tendsto r atTop (𝓝 0)) (h : ∀ k, Higher (Tilted ν) k F) :
    EstimateAt atTop 1 (fun n => divided (F n) (r n)) := by
  intro i j
  exact (average_central hr 0 (i+j) (h (i+j+1)).2.2).mixed (i:=i) (j:=j)

end Tangential.SectionJets
