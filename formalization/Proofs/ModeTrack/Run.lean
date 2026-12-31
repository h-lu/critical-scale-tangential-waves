module
public import Proofs.ModeTrack.Observation

/-! A sequence of reflected modes with arbitrary marks in a fundamental interval. -/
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

structure Run (g : Geometry) (c : Cells) (A : ℝ → Field) (B : ℝ) (H : Steps)
    (U R₀ F : Solutions) (J E M : Steps) (doubles : ℕ → Double)
    {L : ℝ} (b : ModePeak.Bounds L) (σ : Line) (T : ℕ → Line) (Q : ℕ → Pt) : Prop where
  geo : g.Admissible
  planar : c.Planar
  upper : g.Upper c A
  size : 0 < B
  sequence : g.SequenceBound A B H U
  sections : g.Sections c A H U R₀
  eigen : Tendsto J atTop (𝓝 0)
  step : ∀ n, ModeBounds.SmallStep g (H n)
  param : ∀ n, E n ∈ Icc (0:ℝ) 1
  marks : ∀ n, M n ∈ Icc 0 g.ell
  modes : ∀ n, TubeSource.ClassicalMode g (H n) (R₀ n) (fields g H U J n) (E n) (doubles n) (F n)
  weights : Weights g c A H U σ T L
  peaks : Peaks g H F (fields g H U J) b T M Q

namespace Run
variable (e : Run g c A B H U R₀ F J E M doubles b σ T Q)
include e

lemma subseq (hn : StrictMono N) :
    Run g c A B (H ∘ N) (U ∘ N) (R₀ ∘ N) (F ∘ N) (J ∘ N) (E ∘ N) (M ∘ N)
      (doubles ∘ N) b σ (T ∘ N) (Q ∘ N) :=
  ⟨e.geo,e.planar,e.upper,e.size,
    ⟨e.sequence.1.comp hn.tendsto_atTop,hn.tendsto_atTop.eventually e.sequence.2⟩,
    sections_subseq e.sections hn,e.eigen.comp hn.tendsto_atTop,fun _ => e.step _,
    fun _ => e.param _,fun _ => e.marks _,fun _ => e.modes _,e.weights.subseq hn,e.peaks.subseq _⟩

lemma center (hy : Tendsto (base Q) atTop (𝓝 y)) : TubeLimit.Center g H (base Q) y :=
  ⟨e.geo,fun n => (e.step n).pos,e.sequence.1,hy⟩

lemma setup (n : ℕ) : Setup g (H n) (R₀ n) := (e.modes n).setup

lemma locations :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ y s η : ℝ, η ∈ Icc (0:ℝ) 1 ∧
      Tendsto (base (Q ∘ N)) atTop (𝓝 y) ∧ Tendsto (fun n => (Q (N n)).2) atTop (𝓝 s) ∧
      Tendsto (E ∘ N) atTop (𝓝 η) := by
  have hl (n) : base Q n ∈ Icc (-g.ell) (2*g.ell) := by
    have h : base Q n ∈ arc g (M n) := (e.peaks.peak n).base
    exact ⟨by linarith only [h.1,(e.marks n).1],by linarith only [h.2,(e.marks n).2]⟩
  obtain ⟨y,_,i,hi,hy⟩ := isCompact_Icc.tendsto_subseq hl
  have ht (n) : (Q (i n)).2 ∈ Icc (-b.B) b.B := abs_le.mp (e.peaks.bound _)
  obtain ⟨s,_,j,hj,hs⟩ := isCompact_Icc.tendsto_subseq ht
  obtain ⟨η,hη,k,hk,he⟩ := isCompact_Icc.tendsto_subseq (fun n => e.param (i (j n)))
  exact ⟨i ∘ j ∘ k,hi.comp (hj.comp hk),y,s,η,hη,hy.comp (hj.comp hk).tendsto_atTop,
    hs.comp hk.tendsto_atTop,he⟩

end Run

end Tangential.ModeTrack
