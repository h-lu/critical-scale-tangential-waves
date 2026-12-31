module
public import Proofs.Refined.Metric

/-! A single coordinate for an entire sequence with a known limiting stress. -/
@[expose] public noncomputable section
namespace Tangential.Refined
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap GrowthRate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {σ τ H ξ T : Line} {σₙ : ℕ → Line}
  {B ε K L a d t y h : ℝ} {Y S : Steps} {U : Solutions}

open ModePeak ForcedPeak
variable (hc : c.Planar) (hg : g.Admissible) (hl : g.StressLimits c A S U H)

def density (g : Geometry) (c : Cells) (H σ : Line) : Line :=
  fun y => g.b c y * σ (H y)

def half (g : Geometry) (c : Cells) (H σ : Line) :=
  (∫ y in (0:ℝ)..g.ell, density g c H σ y)/2

include hg hl in
lemma cont (hσ : Choice c σ) : Continuous (density g c H σ) :=
  (continuous_const.mul hg.third_cont).mul (hσ.cont.comp_continuous hl.1.continuous hl.2.2.1)

include hc hg hl in
lemma pos (hσ : Choice c σ) (y : ℝ) : 0 < density g c H σ y :=
  mul_pos (ModeAxis.positive hg hc.1 _) (hσ.pos _ (hl.2.2.1 y))

include hc hg hl in
lemma positive (hσ : Choice c σ) : 0 < half g c H σ :=
  half_pos (intervalIntegral.integral_pos hg.length (cont hg hl hσ).continuousOn
    (fun y _ => (pos hc hg hl hσ y).le)
    ⟨0,⟨le_rfl,hg.length.le⟩,pos hc hg hl hσ 0⟩)

include hc hg hl in
lemma bounded :
    ∃ L > 0, ∀ σ, Choice c σ → ModeWeight.BoundedStep (density g c H σ) L := by
  obtain ⟨z,hz⟩ := hg.k_max
  refine ⟨g.b c z*(3/2),mul_pos (ModeAxis.positive hg hc.1 z) (by norm_num),
    fun σ hσ => ⟨(cont hg hl hσ).measurable,fun y => ⟨(pos hc hg hl hσ y).le,?_⟩⟩⟩
  have hu : g.b c y ≤ g.b c z :=
    mul_le_mul_of_nonneg_left (third_mono (hg.pos y) (hz y)) (sqrt_nonneg _)
  exact mul_le_mul hu ((hσ.le _).trans (hσ.upper.2.1.le.trans (min_le_left ..)))
    (hσ.pos _ (hl.2.2.1 y)).le (ModeAxis.positive hg hc.1 z).le

include hc hg hl in
theorem weights (hσ : Choice c σ) :
    ∃ T L, ModeWeight.Weights g c A S U σ (fun _ => T) L ∧
      ∃ m ∈ Icc 0 g.ell, Reach g T m (half g c H σ) := by
  obtain ⟨L,hL,hb⟩ := bounded hc hg hl
  have hs := (hb σ hσ).scale
  refine ⟨ModeWeight.primitive (density g c H σ),L,
    ⟨valid hc hσ,hL,fun _ => hs,?_⟩,?_⟩
  · intro N hN Y y d W hW _ t
    have he := ((hl.2.2.2 N hN y Y d.center).2 W hW).1 0
    rw [he]
    refine ModeWeight.slope (G:=fun _ => density g c H σ)
      (Y:=Y) (fun _ => hb σ hσ) d.pos (fun s => ?_) t
    apply ((cont hg hl hσ).tendsto y).comp
    simpa using d.center.add (d.zero.mul_const s)
  simpa only [ModeWeight.primitive,intervalIntegral.integral_same,sub_zero,half]
    using midpoint hg hs

end Tangential.Refined
