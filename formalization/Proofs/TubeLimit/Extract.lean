module
public import Proofs.TubeLimit.Upper

/-! Subsequence extraction and the matched limit in the original units of the cell problem. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry

variable {g : Geometry} {c : Cells} {h a : Steps} {y B C : ℝ} {A : ℝ → Field}
    {u : Solutions} {W : Field}

lemma read_profile (s : Center g h a y) (hu : g.UpperExpansion c A)
    (hv : Follows (scan g h (g.γ ∘ a) u) W) :
    Points (seen g A h a u) (c.U (view g y W)) := by
  intro p
  have hl := hv _ _ (s.tangent_limit p)
  have hd := twoThirds_pos (s.geo.pos y)
  have he := ((s.upper hu p).sub hl).div s.strength hd.ne'
  have ht : (twoThirds (g.κ y)*c.upper p.1-W (tangent g y p))/twoThirds (g.κ y) =
      c.U (view g y W) p := by
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']
    rfl
  rw [ht] at he
  refine he.congr fun n => ?_
  change (g.Bh A (h n) (site g h a n p) - scan g h (g.γ ∘ a) u n (offset g h a n p)) /
      twoThirds (g.κ (a n)) = deficit A (h n) (u n) (site g h a n p) / _
  rw [Bh,scan,Function.comp_apply,s.based,← sub_div,sub_sub_sub_cancel_right]
  rfl

theorem Sampled.extract (s : Sampled g A h a u y B C) (hu : g.UpperExpansion c A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V, LocalSmooth (seen g A h a u ∘ φ) V ∧ Matched (c.U V) := by
  obtain ⟨φ,W,hφ,hW,hl⟩ := s.focus.profile (U:=u) (add_pos s.Cpos s.Bpos)
    (fun i => (s.layer i).1) s.difference
  have b := s.subseq hφ.tendsto_atTop
  refine ⟨φ,hφ,c.U (view g y W),b.smooth (read_profile b.toCenter hu hl),?_⟩
  rw [Cells.U,Cells.U,sub_sub_cancel]
  exact matched_view s.geo hW

lemma sample_tail (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B h u) (ha : Tendsto a atTop (𝓝 y)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ C, Sampled g A (h ∘ σ) (a ∘ σ) (u ∘ σ) y B C := by
  obtain ⟨d,C,_,hC,hc⟩ := hu.1
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hs.1.eventually (small_iff.mp hc)).and ((hs.1.eventually Wall.Jet.small_one).and hs.2))
  let σ := fun n => N+n
  have hσ : StrictMono σ := fun _ _ ht => Nat.add_lt_add_left ht _
  have ht (n) := hN (σ n) (Nat.le_add_right _ n)
  exact ⟨σ,hσ,C,⟨⟨hg,fun n => (ht n).2.1.1,hs.1.comp hσ.tendsto_atTop,ha.comp hσ.tendsto_atTop⟩,
    hC,hB,fun n => (ht n).2.1.2,fun n => (ht n).1.1,fun n => (ht n).1.2.2.2.1,
    fun n => (ht n).2.2⟩⟩

theorem extract (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B h u) (ha : Tendsto a atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V, LocalSmooth (seen g A h a u ∘ φ) V ∧ Matched (c.U V) := by
  obtain ⟨σ,hσ,C,b⟩ := sample_tail hg hu hB hs ha
  obtain ⟨τ,hτ,V,hV,he⟩ := b.extract hu.2.2
  exact ⟨σ ∘ τ,hσ.comp hτ,V,hV,he⟩

theorem matched (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B h u) (ha : Tendsto a atTop (𝓝 y))
    (hw : LocalSmooth (seen g A h a u) W) : Matched (c.U W) := by
  obtain ⟨σ,hσ,V,hV,he⟩ := extract hg hu hB hs ha
  rw [SmoothLimit.unique (SmoothLimit.subseq hw hσ.tendsto_atTop) hV]
  exact he

end Tangential.TubeLimit

