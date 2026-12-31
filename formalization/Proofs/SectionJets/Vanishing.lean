module
public import Proofs.SectionJets.Through
public import Proofs.TailAxis.Uniform

/-! Uniform jets along a sequence with vanishing positive projection. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open TailAxis
variable {c : Cells} {W R : ℕ → Field} {x : ℕ → ℝ}

lemma at_zero (hc : c.Lines) (hw : ∀ n, PositiveCell c.upper (W n))
    (he : ∀ n, EvenZ (W n)) (hr : ∀ n, UnitFrame (W n) (R n))
    (ha : Tendsto (fun n => P c (W n) (x n)) atTop (𝓝 0)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Converges (fun n => shift (R (a n)) (x (a n))) c.φplus := by
  have hh := uniform_higher (z:=x) hc hw he 4
  obtain ⟨a,f,g,hs,hf,hg⟩ := extract_pair hc.mu_pos hh.1.1
  have hl := law (x:=x ∘ a) hc (fun n => hw (a n)) (ha.comp hs.tendsto_atTop) hf hg
  refine ⟨a,hs,SectionJets.profile (TailAxis.mode hc) ?_ ?_ (fun k => reindex (uniform_higher (z:=x) hc hw he k) a) (shape_smooth _ (P c g 0))
    (.inr (shape_simple hc.mu_pos _)) (fun s z => ?_)⟩
  · intro n
    simp only [Function.comp_apply,normalized,dy_smul]
    exact scaled_rapid (SmoothRapid.y ((hw _).shift _ |>.higher hc.isUpper)) _
  · intro n
    simp only [Function.comp_apply,normalized,dy_smul]
    exact scaled_frame ((hr _).shift ((hw _).smooth hc.isUpper) _).toFrame
      (inv_ne_zero (Tail.proj_pos hc (hw _) _).ne')
  rw [← identify hc hl hf s z]
  exact hf.seq _

end Tangential.SectionJets
