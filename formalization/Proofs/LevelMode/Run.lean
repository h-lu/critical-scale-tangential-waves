module
public import Proofs.LevelMode.Witness

/-! Subsequence selection with nonpositive limiting level and constant weight. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

open ModeAxis ModeCompact ModeScale ModeWindow ModeIntegral Wall.Blowup
variable {r V W φ G₀ : Field} {ρ y s : ℝ} {Y Z : Steps} {Q : ℕ → Pt} {G : Solutions}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds 1} {N : ℕ → ℕ}

variable {D : ℕ → Jet}

structure Run (g : Geometry) (c : Cells) (A : ℝ → Field) (B : ℝ) (H : Steps)
    (U R₀ F : Solutions) (E : Steps) (a : ℝ) (D : ℕ → Jet) (b : ModePeak.Bounds 1)
    (Q : ℕ → Pt) : Prop where
  geo : g.Admissible
  planar : c.Planar
  upper : g.Upper c A
  size : 0 < B
  sequence : g.SequenceBound A B H U
  sections : g.Sections c A H U R₀
  sign : a ≤ 0
  eigen : Tendsto E atTop (𝓝 a)
  step : ∀ n, ModeBounds.SmallStep g (H n)
  modes : ∀ n, ClassicalMode g (H n) (R₀ n) (fields g H U E n) 0 (D n,-D n) (F n)
  peaks : Peaks g H F (fields g H U E) b (fun _ => 0) (fun _ => 0) Q

namespace Run
variable (e : Run g c A B H U R₀ F E a D b Q)
include e

lemma subseq (hn : StrictMono N) :
    Run g c A B (H ∘ N) (U ∘ N) (R₀ ∘ N) (F ∘ N) (E ∘ N) a (D ∘ N) b (Q ∘ N) :=
  ⟨e.geo,e.planar,e.upper,e.size,
    ⟨e.sequence.1.comp hn.tendsto_atTop,hn.tendsto_atTop.eventually e.sequence.2⟩,
    sections_subseq e.sections hn,e.sign,e.eigen.comp hn.tendsto_atTop,fun _ => e.step _,
    fun _ => e.modes _,e.peaks.subseq _⟩

lemma locations : ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ y s : ℝ,
    Tendsto (base (Q ∘ N)) atTop (𝓝 y) ∧ Tendsto (fun n => (Q (N n)).2) atTop (𝓝 s) := by
  have hl (n) : base Q n ∈ Icc (0-g.ell) (0+g.ell) := (e.peaks.peak n).base
  obtain ⟨y,_,i,hi,hy⟩ := isCompact_Icc.tendsto_subseq hl
  have ht (n) : (Q (i n)).2 ∈ Icc (-b.B) b.B := abs_le.mp (e.peaks.bound _)
  obtain ⟨s,_,j,hj,hs⟩ := isCompact_Icc.tendsto_subseq ht
  exact ⟨i ∘ j,hi.comp hj,y,s,hy.comp hj.tendsto_atTop,hs⟩

lemma center (hy : Tendsto (base Q) atTop (𝓝 y)) : TubeLimit.Center g H (base Q) y :=
  ⟨e.geo,fun n => (e.step n).pos,e.sequence.1,hy⟩

lemma identify (d₀ : TubeLimit.Center g H (base Q) y)
    (hs : Tendsto (fun n => (Q n).2) atTop (𝓝 s))
    (hw : LocalSmooth (TubeLimit.seen g A H (base Q) U) W)
    (hf : First (ModeWindow.normalized P H F Q) f) : Possible c := by
  obtain ⟨hm,R,hr,hR⟩ := e.sections.2.2 id strictMono_id y (base Q) d₀.center W hw
  have hρ := ModeAxis.positive e.geo e.planar.1 y
  have hv := ModeWeak.continuous_potential (ModeWeak.coefficients e.planar hm hr).1
  have ht := ModeAxis.tests d₀ hρ e.step (fun n => (e.modes n).setup) e.sections b.Cpos
    (fun n => (e.peaks.reg n).walls) (fun n => (e.modes n).potential) hR
    (LevelMode.potential d₀ e.planar.1 e.upper e.eigen hw) (hv.sub continuous_const)
  exact witness P d₀ hρ e.peaks e.modes ht hf hs e.planar hm hr e.sign

lemma compact (P : Wall.Layer.Patch g) (d₀ : TubeLimit.Center g H (base Q) y)
    (hs : Tendsto (fun n => (Q n).2) atTop (𝓝 s))
    (hw : LocalSmooth (TubeLimit.seen g A H (base Q) U) W) : Possible c := by
  obtain ⟨N,hN,f,hf,_⟩ := ModeWindow.compact P d₀ e.peaks.samples
  have ht := hN.tendsto_atTop
  exact (e.subseq hN).identify (center_subseq d₀ hN) (hs.comp ht) (SmoothLimit.subseq hw ht)
    (P:=P) hf

theorem extract : Possible c := by
  obtain ⟨i,hi,y,s,hy,hs⟩ := e.locations
  have k := e.subseq hi
  obtain ⟨j,hj,W,hw,_⟩ := TubeLimit.extract k.geo k.upper k.size k.sequence hy
  obtain ⟨P⟩ := Wall.Layer.patch_exists e.geo
  exact (k.subseq hj).compact P (center_subseq (k.center hy) hj)
    (hs.comp hj.tendsto_atTop) hw

end Run

end Tangential.LevelMode
