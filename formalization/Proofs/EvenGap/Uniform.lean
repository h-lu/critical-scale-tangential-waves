module
public import Proofs.EvenGap.Exclude

/-! Uniform exclusion of nonnegative even periodic eigenvalues near zero away from the line. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


def Isolated (c : Cells) (W : Field) (T δ : ℝ) :=
  ∀ {a : ℝ}, 0 ≤ a → a < δ → ∀ {f}, Mode c W T a f → NormalDecay f → f = 0

theorem uniform (c : Cells) (hc : c.Planar) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {W T}, Wave c.upper W T → c.stress W 0 ≤ c.HStar-ε →
      Isolated c W T δ := by
  by_contra hn
  push Not at hn
  let bad (δ : ℝ) := ∃ W T a f p, Wave c.upper W T ∧ c.stress W 0 ≤ c.HStar-ε ∧
    0 ≤ a ∧ a < δ ∧ |a| ≤ width c ∧ Peak c W T a f p
  have hf : ∀ᶠ δ in 𝓝[>] (0:ℝ), bad δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (width_pos hc.1))] with δ hδ hδ'
    obtain ⟨W,T,hw,hs,hi⟩ := hn δ hδ
    unfold Isolated at hi
    push Not at hi
    obtain ⟨a,h0,ha,f,hf,hD,hne⟩ := hi
    obtain ⟨g,p,hg⟩ := hf.normalize hw.2.1 hD hne
    exact ⟨W,T,a,g,p,hw,hs,h0,ha,by rw [abs_of_nonneg h0]; exact (ha.trans hδ').le,hg⟩
  obtain ⟨δ,hδ,hh⟩ := frequently_iff_seq_forall.mp hf.frequently
  choose W T a f p hw hs h0 ha h1 hd using hh
  have hl : Tendsto a atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_nhdsWithin_iff.mp hδ).1 h0 (fun n => (ha n).le)
  obtain ⟨F,P,h⟩ := hc.1.valley_path
  obtain ⟨H,hH,j,hj,hj'⟩ := isCompact_Icc.tendsto_subseq (x:=fun n => c.stress (W n) 0)
    (fun n => show c.stress (W n) 0 ∈ Icc 0 (c.HStar-ε) from
      ⟨(h.all_waves (hw n)).1.1.le,hs n⟩)
  exact exclude hc (W:=W ∘ j) (T:=T ∘ j) (a:=a ∘ j) (f:=f ∘ j) (p:=p ∘ j)
    (fun n => hw _) (fun n => h1 _) (fun n => hd _) (hl.comp hj.tendsto_atTop) hj'
    (hH.2.trans_lt (sub_lt_self _ he))

end Tangential.EvenGap

