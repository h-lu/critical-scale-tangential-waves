module
public import Proofs.PhaseUpper.Source
public import Proofs.Expansion.Finish
public import Proofs.WindowTest.Center

/-! Retain the upper expansion on a fixed physical tube before imposing the moving cutoff. -/
@[expose] public noncomputable section
namespace Tangential.PhaseUpper
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhasePath PhaseScale PhaseLaw PhaseStep
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A : ℝ → Field} {f : ℕ → Field} {u : Field} {n i j : ℕ}

open Wall.Expansion

structure Trace (g : Geometry) (c : Cells) (A T : ℝ → Field) (δ : ℝ) : Prop where
  radius : 0 < δ
  series : All δ T
  near : EqualsNear δ T (physical g A)
  periodic : Repeat g.ell T
  start : term T 0 = fun x => g.B₀ c.upper x.1 x.2

lemma trace_exists (hg : g.Admissible) (hc : c.Lines) (ha : g.Upper c A) :
    ∃ T δ, Trace g c A T δ := by
  obtain ⟨a,C,ha,hC,hs⟩ := WindowTest.selected hg ha
  obtain ⟨b⟩ := Wall.Jet.chart_exists hg
  let T := smoothTrace g (b.view A)
  have hd := half_pos b.positive
  have hk := half_lt_self b.positive
  have hv := covariant_view b hs
  have hi (n) := b.cartesian hc ha hC hs n
  have hf : Series (b.δ/2) T := (trace_series hg hd hk (hi 0).base).congr
    ((hv.agree hg).mono fun _ ht => ht.symm)
  have h : All (b.δ/2) T := fun n => regular hd hf (transfer hg hd hk hv (hi n))
  refine ⟨T,b.δ/2,hd,h,agrees b hs,period b hs,?_⟩
  funext p
  apply tendsto_nhds_unique (h.first hd p)
  rw [← Wall.Jet.normal_value hg]
  refine (b.principal_limit hc ha hC hs _ _).congr' ?_
  exact (hv.agree hg).mono fun _ ht => congrFun ht.symm p

lemma Trace.source {T : ℝ → Field} {δ : ℝ} (ht : Trace g c A T δ) (i : ℕ) :
    Source g (term T i) :=
  ⟨(term_smooth ht.series ht.radius ht.periodic i).1,
   (term_smooth ht.series ht.radius ht.periodic i).2,term_growth ht.series ht.radius i⟩

end Tangential.PhaseUpper
