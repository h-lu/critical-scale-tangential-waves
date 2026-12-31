module
public import Proofs.ModeWeak.Limit
public import Proofs.SectionSample.Tracking

/-! A continuous positive growth rate chosen once for all translated cell limits. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeLimit SectionJets SectionSample SmoothLimit ModePeak

variable {c : Cells} {g : Geometry} {σ τ : Line} {A : ℝ → Field}
  {h y z a t L η : ℝ} {H Y D : Steps} {N : ℕ → ℕ}
  {F U : Solutions} {f r W R : Field}

structure Rate (c : Cells) (σ : Line) : Prop where
  cont : ContinuousOn σ (Icc 0 c.HStar)
  pos : ∀ s ∈ Icc 0 c.HStar, 0 < σ s
  growth : ∀ W R, Matched (c.U W) → Direction c W R → ∀ η ∈ Icc (0:ℝ) 1,
    ∀ v, WeakZero c W R η v →
    (∃ C : ℝ, 0 < C ∧ ∀ t, localN v.1.1 t ≤ C*exp (σ (c.stress W 0)*|t|)) →
    ∃ f : Field, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] v.1.1 ∧ GrowthConclusion R f η (σ (c.stress W 0))

lemma rate (hc : c.Planar) : ∃ σ, Rate c σ := by
  obtain ⟨σ,hσ,hp,_,_,he⟩ := hc.growing
  exact ⟨σ,hσ,hp,he⟩

lemma range (hc : c.Planar) (hw : Matched (c.U W)) :
    c.stress W 0 ∈ Icc 0 c.HStar := by
  rcases matched_cases hc hw with rfl|rfl|⟨a,rfl⟩|⟨T,hT,a,rfl⟩
  · simp [Cells.stress,hc.1.hStar_pos.le]
  · exact ⟨hc.1.hStar_pos.le,le_rfl⟩
  · exact Ico_subset_Icc_self (GrowthGap.Base.range (.inl rfl) hc a)
  exact Ico_subset_Icc_self
    (GrowthGap.Base.range (.inr ⟨T,(hc.2.2.2.2.1.1 T hT).1⟩) hc a)

lemma shift_stress (hc : c.Lines) (hw : Matched (c.U W)) (a : ℝ) :
    c.stress (shift W a) 0 = c.stress W 0 := by
  rcases (hc.matched_iff _).mp hw with rfl|hp
  · rfl
  exact hc.stress_shift hp a

lemma Rate.bound (hσ : Rate c σ) (hc : c.Planar) (hg : g.Admissible) :
    ∃ L > 0, ∀ y W, Matched (c.U W) → g.b c y * σ (c.stress W 0) ∈ Icc 0 L := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=0) (b:=c.HStar)).exists_bound_of_continuousOn hσ.cont
  obtain ⟨z,hz⟩ := hg.k_max
  have hp := ModeAxis.positive hg hc.1
  refine ⟨g.b c z*(|B|+1),mul_pos (hp z) (by positivity),fun y W hw => ?_⟩
  have hm := range hc hw
  have ht := hσ.pos _ hm
  have hu : g.b c y ≤ g.b c z :=
    mul_le_mul_of_nonneg_left (third_mono (hg.pos y) (hz y)) (sqrt_nonneg _)
  exact ⟨(mul_pos (hp y) ht).le,mul_le_mul hu ((le_abs_self _).trans
    ((((Real.norm_eq_abs _).symm.le.trans (hB _ hm)).trans (le_abs_self B)).trans (lt_add_one _).le))
    ht.le (hp z).le⟩

end Tangential.ModeWeight
