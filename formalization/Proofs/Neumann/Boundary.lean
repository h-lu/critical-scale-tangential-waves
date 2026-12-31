module
public import Proofs.Neumann.Patch

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {b : Jet} {u F r s t : Field}

lemma Domain.smooth_neumann (h : Domain S) (hb : HOne S b) (hf : L S F)
    (he : equation S b F) (hl : Polynomial S b F r s t)
    (hu : ContinuousOn u (closure S)) (hi : b.1 =ᵐ[μ S] u) :
    ContDiffOn ℝ ∞ u (closure S) ∧ Neumann S u := by
  have hs : ContDiffOn ℝ ∞ u (closure S) := by
    intro z hz
    obtain ⟨c,O,ho,hm⟩ := h.patch hz
    obtain ⟨P,hp,hm',hsm,_⟩ := ho.local_smooth h.opened hb hf he hl hu hi hm
    exact hp.smooth_back hsm hz hm'
  refine ⟨hs,fun z hz f hdef => ?_⟩
  obtain ⟨c,O,ho,hm⟩ := h.patch hz.1
  obtain ⟨P,hp,hm',_,hn⟩ := ho.local_smooth h.opened hb hf he hl hu hi hm
  obtain ⟨p,rfl⟩ := c.φ.surjective z
  rw [Homeomorph.symm_apply_apply] at hm'
  apply hp.neumann h.opened hm' hz (hs.differentiableOn (by simp) _ hz.1) _ hdef
  have hz' := hp.zero_coord h.opened hm' hz
  have heq : (p.1,0) = p := Prod.ext rfl hz'.symm
  simpa only [heq] using hn p.1 (by rwa [heq])

end Tangential.Wall
