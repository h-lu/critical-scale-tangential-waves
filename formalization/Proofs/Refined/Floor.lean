module
public import Proofs.Refined.Length

/-! The half length converges to the prescribed integral over the zero-stress set. -/
@[expose] public noncomputable section
namespace Tangential.Refined
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap GrowthRate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {σ τ H ξ T : Line} {σₙ : ℕ → Line}
  {B ε K L a d t y h : ℝ} {Y S : Steps} {U : Solutions}

open ModePeak ForcedPeak
variable (hc : c.Planar) (hg : g.Admissible) (hl : g.StressLimits c A S U H)

def limit (g : Geometry) (c : Cells) (H : Line) : Line :=
  {y | H y = 0}.indicator (fun y => c.μ * third (g.κ y))

include hc hl in
lemma point (h₀ : Tendsto (fun n => σₙ n 0) atTop (𝓝 (first c)))
    (hpos : ∀ z ∈ Ioc 0 c.HStar, Tendsto (fun n => σₙ n z) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => density g c H (σₙ n) y) atTop (𝓝 (limit g c H y)) := by
  rcases (hl.2.2.1 y).1.eq_or_lt with hz|hz
  · rw [limit,indicator_of_mem (show y ∈ {z | H z = 0} from hz.symm)]
    simp only [density,← hz]
    have he : g.b c y * first c = c.μ * third (g.κ y) := by
      have := sqrt_pos.mpr hc.1.v₀_pos
      rw [Geometry.b,first]
      field_simp
    rw [← he]
    exact h₀.const_mul _
  rw [limit,indicator_of_notMem (show y ∉ {z | H z = 0} from hz.ne')]
  simpa only [density,mul_zero] using (hpos _ ⟨hz,(hl.2.2.1 y).2⟩).const_mul (g.b c y)

include hg hl in
lemma integral :
    (∫ y in (0:ℝ)..g.ell, limit g c H y)/2 = -g.spacingFloor c H := by
  have hm : MeasurableSet {y | H y = 0} :=
    isClosed_eq hl.1.continuous continuous_const |>.measurableSet
  simp only [limit,intervalIntegral.integral_of_le hg.length.le,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  rw [setIntegral_indicator hm,integral_const_mul,Geometry.spacingFloor]
  change (c.μ * ∫ y in {y ∈ Ico 0 g.ell | H y = 0}, third (g.κ y))/2 = _
  ring

include hc hg hl in
theorem distance :
    ∀ ε > 0, ∃ σ, Choice c σ ∧ half g c H σ < -g.spacingFloor c H + ε := by
  obtain ⟨σₙ,hσ,h₀,hpos⟩ := family hc
  obtain ⟨L,hL,hb⟩ := bounded hc hg hl
  have he : Tendsto (fun n => ∫ y in (0:ℝ)..g.ell, density g c H (σₙ n) y)
      atTop (𝓝 (∫ y in (0:ℝ)..g.ell, limit g c H y)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (Eventually.of_forall fun n => (cont hg hl (hσ n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun y _ => (hb _ (hσ n)).norm_le _)
      intervalIntegrable_const (Eventually.of_forall fun y _ => point hc hl h₀ hpos y)
  have hh := he.div_const 2
  rw [integral hg hl] at hh
  intro ε hε
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨_,hσ n,hn⟩

end Tangential.Refined
