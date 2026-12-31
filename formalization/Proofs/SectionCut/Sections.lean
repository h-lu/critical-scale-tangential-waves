module
public import Proofs.SectionCut.Limit

/-! Existence of Sections with the full fast derivative, support, pairing and moving limit requirements. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

open SmoothLimit TubeLimit
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h : Steps} {u : Solutions} {B : ℝ}

theorem sections (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B h u) :
    ∃ R, g.Sections c A h u R := by
  let F := raw hc g A h u
  have hf : Raw g c A h u F := raw_exists hc hg hs.1 A u
  obtain ⟨G,⟨b,hb,hG⟩,he⟩ := finish_control hc hg hu hB hs hf
  obtain ⟨hh,hp⟩ := tendsto_nhdsWithin_iff.mp hs.1
  refine ⟨fun n => physical (h n) (G n),?_,?_,?_⟩
  · filter_upwards [hs.1.eventually (valid hg),hf.period,length_lower hc hg hu hB hs hf,he]
      with n hv hT hl hn
    rw [hn]
    exact unit hg hv hl hT (hn ▸ hG.smooth n)
  · intro i j
    obtain ⟨C,hC,hc'⟩ := hG.mixed_est j i
    refine ⟨b,C,hb,hC,?_⟩
    filter_upwards [hp] with n hn y s
    rw [physical_mixed (hG.smooth n) hn]
    exact hc' n (s,y/h n)
  intro N hN y a ha W hw
  have hs' : g.SequenceBound A B (h ∘ N) (u ∘ N) :=
    ⟨hs.1.comp hN.tendsto_atTop,hN.tendsto_atTop.eventually hs.2⟩
  have hm := TubeLimit.matched hg hu hB hs' ha hw
  obtain ⟨R,hR⟩ := pick hc hm
  refine ⟨hm,rescaled c R,hR.direction hc.1,?_⟩
  obtain ⟨d,hd,hD⟩ := hf.decay
  have h₀ : Control (-d) (F ∘ N) := hD.localize fun i _ => ⟨N i,EventuallyEq.rfl⟩
  have h₁ : Control (-b) (G ∘ N) := hG.localize fun i _ => ⟨N i,EventuallyEq.rfl⟩
  have ht := weighted_limit (z:=center (h ∘ N) a) hg hd h₀ (hh.comp hN.tendsto_atTop)
    (hf.limit N hN y a ha W R hw hR)
    (zoom_unit (scale_pos hg y) (hR.regular hc.1).2.2.1) (hN.tendsto_atTop.eventually he) hb h₁
  rw [zoom_physical hc.1 g R y] at ht
  refine Agreement.congr ?_ ht
  intro t _
  filter_upwards [hN.tendsto_atTop.eventually hp] with n hn x _
  exact EventuallyEq.of_eq (physical_window hn (G (N n)) (a n)).symm

end Tangential.SectionCut
