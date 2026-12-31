module
public import Proofs.ModeLocate.Locate

/-! Data available at any bounded moving coordinate near the normalized peak. -/
@[expose] public noncomputable section
namespace Tangential.ModeTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModePeak ModeWindow ModeWeight ModeCompact ModeScale ModeIntegral
open Reflection ModeAxis ModeLocate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a ρ y s t L B η : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {T : ℕ → Line} {σ : Line}
  {H M Y Z E J D : Steps} {Q : ℕ → Pt} {N : ℕ → ℕ} {U V F G R₀ : Solutions}
  {doubles : ℕ → Double} {f W R : Field} {p : Pt}

lemma test_subseq (e : Test ρ H F f) (hn : StrictMono N) :
    Test ρ (H ∘ N) (F ∘ N) f := by
  refine ⟨fun n => e.smooth _,fun n => e.cut _,?_,ModeWeak.follows_subseq e.limit hn,e.cont⟩
  obtain ⟨a,C,ha,hC,h⟩ := e.fall
  exact ⟨a,C,ha,hC,hn.tendsto_atTop.eventually h⟩

lemma bg_subseq (e : Background ρ H F f) (hn : StrictMono N) :
    Background ρ (H ∘ N) (F ∘ N) f := by
  refine ⟨fun n => e.smooth _,fun A => ?_,ModeWeak.follows_subseq e.limit hn,e.cont⟩
  obtain ⟨C,hC,h⟩ := e.bound A
  exact ⟨C,hC,hn.tendsto_atTop.eventually h⟩

structure Observation (P : Wall.Layer.Patch g) (c : Cells) (ρ y : ℝ) (H Y Z E : Steps)
    (F R₀ : Solutions) (η : ℝ) (f R : Field) : Prop where
  lines : c.Lines
  center : TubeLimit.Center g H Y y
  unit : 0 < ρ
  value : ρ = g.b c y
  norm : ∀ n, Z n ≠ 0
  parameter : Tendsto E atTop (𝓝 η)
  setup : ∀ n, Setup g (H n) (R₀ n)
  smooth : ∀ n, ContDiffOn ℝ ∞ (F n) g.closed
  axis : Edge ρ H (axes ρ H Y R₀) R
  wave : Ambient ρ H (waves P ρ H Y Z F) f
  positive : ∀ p, 0 < R p
  data : ∀ s, Deformation.data R f η s ≠ 0
  orient : η = 1 → ∀ s, Avoids (oriented R f s) (sectionData f s)

lemma Observation.subseq (e : Observation P c ρ y H Y Z E F R₀ η f R) (hn : StrictMono N) :
    Observation P c ρ y (H ∘ N) (Y ∘ N) (Z ∘ N) (E ∘ N) (F ∘ N) (R₀ ∘ N) η f R :=
  ⟨e.lines,center_subseq e.center hn,e.unit,e.value,fun n => e.norm _,e.parameter.comp hn.tendsto_atTop,
    fun n => e.setup _,fun n => e.smooth _,
    ⟨test_subseq e.axis.toTest hn,test_subseq e.axis.tangent hn,e.axis.regular⟩,
    ⟨bg_subseq e.wave.toBackground hn,bg_subseq e.wave.tangent hn,e.wave.regular⟩,
    e.positive,e.data,e.orient⟩

end Tangential.ModeTrack
