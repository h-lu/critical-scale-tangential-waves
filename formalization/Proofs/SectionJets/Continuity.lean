module
public import Proofs.SectionJets.Bounds

/-! Continuity in local smooth topology for the selected direction, with both line limits included. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open SmoothLimit
variable {c : Cells} {W R : ℕ → Field} {f r : Field}

lemma trace_subsequence (hc : c.Planar) (hw : ∀ n, Pick c (W n) (R n))
    (hf : Pick c f r) (hl : Points W f) (s : ℝ) :
    ∃ a : ℕ → ℕ, Tendsto (fun n => R (a n) (s,0)) atTop (𝓝 (r (s,0))) := by
  have fixed {u : Field} (hu : ∃ᶠ n in atTop, W n = u) :
      ∃ a : ℕ → ℕ, Tendsto (fun n => R (a n) (s,0)) atTop (𝓝 (r (s,0))) := by
    obtain ⟨a,ha,he⟩ := frequently_iff_seq_forall.mp hu
    have heq : f = u := funext fun p => tendsto_nhds_unique ((hl p).comp ha)
      (tendsto_const_nhds.congr fun n => (congrFun (he n) p).symm)
    subst f
    refine ⟨a,tendsto_const_nhds.congr (fun n => ?_)⟩
    have ht : Pick c u (R (a n)) := he n ▸ hw (a n)
    exact congrFun (hf.unique ht hc) _
  by_cases h0 : ∃ᶠ n in atTop, W n = 0
  · exact fixed h0
  by_cases h1 : ∃ᶠ n in atTop, W n = liftLine c.w₀
  · exact fixed h1
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((not_frequently.mp h0).and (not_frequently.mp h1))
  let b (i : ℕ) := N+i
  have hb : StrictMono b := fun _ _ h => Nat.add_lt_add_left h N
  have hh (i) : PositiveCell c.upper (W (b i)) ∧ UnitFrame (W (b i)) (R (b i)) := by
    have he := hN (b i) (Nat.le_add_right ..)
    exact ((hw (b i)).resolve_left (fun e => he.1 e.1)).resolve_left (fun e => he.2 e.1)
  obtain ⟨a,_,_,ht⟩ := variable_limit (R:=R ∘ b) hc (fun n => (hh n).1)
    (fun n => (hh n).2) hf (hl.subseq hb.tendsto_atTop)
  exact ⟨b ∘ a,ht.val s⟩

theorem continuity (hc : c.Planar) (hw : ∀ n, Pick c (W n) (R n))
    (hf : Pick c f r) (hl : Points W f) : LocalSmooth R r := by
  refine (bounded hc hw).limit (fun p => ?_)
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have ht : Points (fun n => shift (W (σ n)) p.2) (shift f p.2) :=
    fun x => (hl (x.1,x.2+p.2)).comp hσ
  obtain ⟨a,ha⟩ := trace_subsequence hc (fun n => (hw (σ n)).shift hc.1 p.2)
    (hf.shift hc.1 p.2) ht p.1
  refine ⟨a,?_⟩
  simpa only [shift,zero_add,Function.comp_def] using ha

end Tangential.SectionJets
