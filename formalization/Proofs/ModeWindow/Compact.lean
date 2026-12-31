module
public import Proofs.ModeWindow.Derivative

/-! Subsequential convergence on moving windows and inheritance of the stripwise exponential tail. -/
@[expose] public noncomputable section
namespace Tangential.ModeWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeChart ModeCompact Wall Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L t s y S : ℝ} {p q x : Pt} {f V : Field}
  {H Y Z T : Steps} {U W F : Solutions} {X : ℕ → Pt} {b : ModePeak.Bounds L}

variable (P : Layer.Patch g)

variable {r : ℝ}

def Tail (g : Geometry) (H : Steps) (F : Solutions) (r : ℝ) :=
  ∀ A : ℝ, ∃ M > 0, ∀ᶠ n in atTop, ∀ p : Pt, |H n*p.1| ≤ g.r₀/4 → |p.2| ≤ A →
    Guard (F n) p (M*exp (-r*|p.1|))

def StripDecay (f : Field) (r : ℝ) :=
  ∀ A : ℝ, ∃ M > 0, ∀ p : Pt, |p.2| ≤ A → Guard f p (M*exp (-r*|p.1|))

lemma Tail.limit (h : Tail g H F r) (hg : g.Admissible) (hH : Tendsto H atTop (𝓝[>] 0))
    (hf : First F f) : StripDecay f r := by
  have ht : Tendsto H atTop (𝓝 0) := hH.mono_right nhdsWithin_le_nhds
  intro A
  obtain ⟨M,hM,he⟩ := h A
  refine ⟨M,hM,fun p hp => ?_⟩
  have hi : Tendsto (fun n => |H n*p.1|) atTop (𝓝 0) := by simpa using (ht.mul_const p.1).abs
  have hb := (he.and (hi.eventually (ge_mem_nhds (show 0 < g.r₀/4 by
    linarith [hg.tubular.1])))).mono fun n hn => hn.1 p hn.2 hp
  exact ⟨le_of_tendsto (hf.value.point p).abs (hb.mono fun _ hu => hu.1),
    le_of_tendsto (hf.normal.point p).abs (hb.mono fun _ hu => hu.2.1),
    le_of_tendsto (hf.tangent.point p).abs (hb.mono fun _ hu => hu.2.2)⟩

lemma tail (hH : Tendsto H atTop (𝓝[>] 0))
    (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n)) :
    Tail g H (viewed P H Y Z U) (b.a/2) := by
  intro A
  obtain ⟨M,hM,he⟩ := ModeChart.guard P b A
  exact ⟨M,hM,(hH.eventually he).mono fun n hn => hn (v n)⟩

lemma center_subseq (d : TubeLimit.Center g H Y y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TubeLimit.Center g (H ∘ φ) (Y ∘ φ) y :=
  ⟨d.geo,fun _ => d.pos _,d.small.comp hφ.tendsto_atTop,d.center.comp hφ.tendsto_atTop⟩

theorem compact (d : TubeLimit.Center g H Y y)
    (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f,
      First (viewed P H Y Z U ∘ φ) f ∧ StripDecay f (b.a/2) := by
  obtain ⟨φ,hφ,f,hf⟩ := ModeChart.compact P d.small v
  have he := transfer P (center_subseq d hφ) (W:=W ∘ φ) (U:=U ∘ φ) (Z:=Z ∘ φ)
    (fun n => v (φ n)) (f:=f) hf
  have ht := tail P d.small v
  have hu : Tail g (H ∘ φ) (viewed P H Y Z U ∘ φ) (b.a/2) := by
    intro A
    obtain ⟨M,hM,hm⟩ := ht A
    exact ⟨M,hM,hφ.tendsto_atTop.eventually hm⟩
  exact ⟨φ,hφ,_,he,hu.limit P.geo (d.small.comp hφ.tendsto_atTop) he⟩

end Tangential.ModeWindow
