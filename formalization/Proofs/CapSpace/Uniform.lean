module
public import Proofs.CapSpace.Map

/-! Uniform normal-line decay and strong estimates from the all-orders construction. -/
@[expose] public noncomputable section
namespace Tangential.CapSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
open PhaseDecay hiding wave

variable {p q : Point} {f k u v : Line} {X Y : Pair} {B C e : ℝ}

variable {U V : ℝ → Data} {L : Set Point}

lemma rapid (hu : PhaseLine.Uniform L I₀ n U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ∀ s,
      |U h p s| ≤ C * h^n * weight s := by
  obtain ⟨C,hC,hb⟩ := hu.decay.base (-1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh p hp s
  refine (hh (p.1,p.2.1,s,p.2.2) hp).trans_eq ?_
  change C * (weight s * h^n) = _
  ring

lemma norm_rate (hu : PhaseLine.Uniform L I₀ n U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖pack (U h p)‖ ≤ C * h^n := by
  obtain ⟨C,hC,hb⟩ := rapid hu
  refine ⟨C*‖pack weight‖+1,by positivity,?_⟩
  filter_upwards [hb,hu.family,self_mem_nhdsWithin] with h hh hm ht p hp
  have ht' : 0 < h := ht
  exact (bound (PhaseLine.square hm.param (hu.cover hp)) (by positivity) (hh p hp)).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))

lemma data_rate (hu : PhaseLine.Uniform L I₀ n U) (hv : PhaseLine.Uniform L I₀ n V) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖data (U h) (V h) p‖ ≤ C * h^n := by
  obtain ⟨C,hC,hb⟩ := norm_rate hu
  obtain ⟨D,hD,hd⟩ := norm_rate hv
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hb,hd] with h hh ht p hp
  rw [Prod.norm_def,max_le_iff,add_mul]
  exact ⟨(hh p hp).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (ht p hp))),
    (ht p hp).trans (le_add_of_nonneg_left ((norm_nonneg _).trans (hh p hp)))⟩

lemma col_bound (d : Built g c A I₀) (q : Point) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖col d h q p‖ ≤ C := by
  simpa only [pow_zero,mul_one] using! data_rate ((position d).next q) ((conjugate d).next q)

lemma second_bound (d : Built g c A I₀) (q w : Point) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀,
      ‖fderiv ℝ (col d h q) p w‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := data_rate (((position d).next q).next w) (((conjugate d).next q).next w)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,d.valid] with h hh hv p hp
  rw [col_d hv hp]
  simpa only [pow_zero,mul_one] using! hh p hp

lemma area_bound (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀,
      |skew (col d h ex p) (col d h ey p) + 1| ≤ 1/4 := by
  obtain ⟨C,hC,hb⟩ := (flat_area d 1).base
  filter_upwards [hb,d.valid,show ∀ᶠ h in 𝓝[>] (0:ℝ), C*h ≤ 1/4 from
    ((continuousAt_id.const_mul C).continuousWithinAt.eventually (ge_mem_nhds (by simp)))] with h hh hv hs p hp
  rw [area_eq hv hp]
  have he := hh p hp
  simp only [PhaseBound.weight,zero_mul,exp_zero,one_mul,Pi.add_apply,Pi.one_apply,pow_one] at he
  exact he.trans hs

end Tangential.CapSpace
