module
public import Proofs.PairLimit.Amplitude

/-! Case split at the second matched limit of a normalized physical difference. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

lemma restrict (h : g.SequenceBound A B H G) (hn : StrictMono N) :
    g.SequenceBound A B (H ∘ N) (G ∘ N) :=
  ⟨h.1.comp hn.tendsto_atTop,hn.tendsto_atTop.eventually h.2⟩

variable (e : Scene g c A B H U (means g H U G) (diffs A H U G) R₀ ξ M b σ T Q K P y s W f)
include e

lemma exclude (h₀ : c.μ / √c.v₀ < σ 0)
    (h₂ : LocalSmooth (TubeLimit.seen g A H (base Q) G) D₀) (hm : Matched (c.U D₀)) :
    False := by
  by_cases h : W = D₀
  · subst D₀
    exact e.impossible (same e.focus e.planar.1 e.upper e.cell h₂)
  obtain ⟨_,he⟩ := multiple e h₂
  exact e.exclude (PairEnds.detected e.planar e.weights.rate h₀ e.matched hm h he)

omit e in
theorem impossible (h₀ : c.μ / √c.v₀ < σ 0) (hs : g.SequenceBound A B H G)
    (r : Run g c A B H U (means g H U G) (diffs A H U G) R₀ ξ M b σ T Q K) :
    False := by
  obtain ⟨P⟩ := Wall.Layer.patch_exists r.geo
  obtain ⟨N,hN,y,s,W,f,j⟩ := r.extract P
  obtain ⟨i,hi,D₀,hd,hm⟩ := TubeLimit.extract r.geo r.upper r.size (restrict hs hN) j.point
  exact exclude (G:=G ∘ N ∘ i) (j.subseq hi) h₀ hd hm

end Tangential.PairLimit
