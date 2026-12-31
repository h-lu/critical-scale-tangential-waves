module
public import Proofs.SectionCut.Mass

/-! A uniform lower bound for the cut lengths from compactness of the arclength circle. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

open SmoothLimit TubeLimit
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a : Steps}
  {u F : Solutions} {B y : ℝ} {N : ℕ → ℕ} {W R : Field}

lemma length_limit (hc : c.Lines) (hg : g.Admissible) (hf : Raw g c A h u F)
    (hh : Tendsto (h ∘ N) atTop (𝓝 0)) (hN : StrictMono N) (ha : Tendsto a atTop (𝓝 y))
    (hv : LocalSmooth (seen g A (h ∘ N) a (u ∘ N)) W) (hr : Pick c W R) :
    Tendsto (fun n => size (cut (h (N n)) (F (N n))) (center (h ∘ N) a n)) atTop (𝓝 1) := by
  obtain ⟨d,hd,hD⟩ := hf.decay
  have hl := hf.limit N hN y a ha W R hv hr
  have ht := mass_limit hd (hD.move N (center (h ∘ N) a)) hh hl
    (zoom_unit (scale_pos hg y) (hr.regular hc).2.2.1)
  simpa only [← cut_shift,size_shift,Function.comp_apply] using ht

lemma reduce_section (hg : g.Admissible) {h : ℝ} {f : Field} (hh : 0 < h)
    (hf : Period f (g.ell/h)) (z : ℝ) :
    ∃ a ∈ Icc 0 g.ell, size (cut h f) z = size (cut h f) (a/h) := by
  obtain ⟨t,ht,he⟩ := SmallAxis.reduce (div_pos hg.length hh) z
  refine ⟨t*h,⟨mul_nonneg ht.1 hh.le,(le_div_iff₀ hh).mp ht.2⟩,?_⟩
  rw [mul_div_cancel_right₀ _ hh.ne',← size_shift,cut_shift,he f hf,← cut_shift,size_shift]

theorem length_lower (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B h u) (hf : Raw g c A h u F) :
    ∀ᶠ n in atTop, ∀ z, 1/2 ≤ size (cut (h n) (F n)) z := by
  by_contra! hn
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hs.1
  obtain ⟨σ,hσ,he⟩ := extraction_of_frequently_atTop (hn.and_eventually (hp.and hf.period))
  choose z hz using fun i => (he i).1
  choose a ha hq using fun i => reduce_section hg (he i).2.1 (he i).2.2 (z i)
  obtain ⟨y,_,b,hb,hy⟩ := isCompact_Icc.tendsto_subseq ha
  let k := σ ∘ b
  have hk : StrictMono k := hσ.comp hb
  have hs' : g.SequenceBound A B (h ∘ k) (u ∘ k) :=
    ⟨hs.1.comp hk.tendsto_atTop,hk.tendsto_atTop.eventually hs.2⟩
  obtain ⟨τ,hτ,W,hw,hm⟩ := TubeLimit.extract hg hu hB hs' hy
  obtain ⟨R,hR⟩ := pick hc hm
  have hs'' := hk.comp hτ
  have hl := length_limit hc.1 hg hf (ht.comp hs''.tendsto_atTop) hs''
    (hy.comp hτ.tendsto_atTop) hw hR
  obtain ⟨n,hn⟩ := (hl.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).exists
  exact (hz (b (τ n))).not_ge ((hq (b (τ n))).symm ▸ hn)

end Tangential.SectionCut
