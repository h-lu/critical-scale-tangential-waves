module
public import Proofs.ModeWeight.Primitive

/-! Choose a tangential coordinate whose slope agrees with the growth rate in every moving window. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeLimit SectionJets SectionSample SmoothLimit ModePeak

variable {c : Cells} {g : Geometry} {σ τ : Line} {A : ℝ → Field}
  {h y z a t L η : ℝ} {H Y D : Steps} {N : ℕ → ℕ}
  {F U : Solutions} {f r W R : Field}

variable {T : ℕ → Line} {M : Steps}

structure Weights (g : Geometry) (c : Cells) (A : ℝ → Field) (H : Steps) (U : Solutions)
    (σ : Line) (T : ℕ → Line) (L : ℝ) : Prop where
  rate : Rate c σ
  pos : 0 < L
  scale : ∀ n, ModePeak.Scale (T n) L
  limit : ∀ (N : ℕ → ℕ), StrictMono N → ∀ Y y, Center g (H ∘ N) Y y →
    ∀ W, LocalSmooth (seen g A (H ∘ N) Y (U ∘ N)) W → Matched (c.U W) → ∀ t,
      Tendsto (fun n => (T (N n) (Y n+H (N n)*t)-T (N n) (Y n))/H (N n))
        atTop (𝓝 (g.b c y * σ (c.stress W 0)*t))

lemma Weights.subseq (v : Weights g c A H U σ T L) (hn : StrictMono N) :
    Weights g c A (H ∘ N) (U ∘ N) σ (T ∘ N) L :=
  ⟨v.rate,v.pos,fun n => v.scale _,fun _ h => v.limit _ (hn.comp h)⟩

lemma Weights.increment (v : Weights g c A H U σ T L) (d : Center g H Y y)
    (h : LocalSmooth (seen g A H Y U) W) (hw : Matched (c.U W)) (t : ℝ) :
    Tendsto (fun n => (T n (Y n+H n*t)-T n (Y n))/H n)
      atTop (𝓝 (g.b c y * σ (c.stress W 0)*t)) :=
  v.limit id strictMono_id _ _ d W h hw t

theorem weights (hc : c.Planar) (hg : g.Admissible) (A : ℝ → Field) (H : Steps) (U : Solutions) :
    ∃ σ T L, Weights g c A H U σ T L := by
  obtain ⟨σ,hσ⟩ := rate hc
  obtain ⟨L,hL,hb⟩ := hσ.bound hc hg
  let G (n : ℕ) := step hc g σ A n (H n) (U n)
  have hi (n) : BoundedStep (G n) L :=
    ⟨meas hc g σ A n _ _,fun y => hb _ _ ((best hc n _).chosen.matched hc.1)⟩
  refine ⟨σ,primitive ∘ G,L,hσ,hL,fun n => (hi n).scale,fun N hn Y y d W h hw t => ?_⟩
  exact slope (G:=G ∘ N) (Y:=Y) (fun n => hi _) d.pos
    (step_limit hc hσ d hn.tendsto_atTop h hw) t

end Tangential.ModeWeight
