module
public import Proofs.Arc.Sign

@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Smooth reparametrization and a signed tubular neighborhood for the
regular closed crossing, with the Euclidean distance of the frozen problem. -/
theorem Support.arclength (Ω : Set Pt) (p q : Field) (data : Crossing Ω p q) :
    ∃ g : Geometry, g.Ω = Ω ∧ g.p = p ∧ g.q = q ∧ g.Admissible := by
  obtain ⟨ho,hc,hb,hd,hp,hq,hz,hi,hg,f,hf,he,ht,hs,hu⟩ := data
  obtain ⟨γ,L,hγ,hL,hsm,hper,hangle,hunit⟩ := Arc.parametrize hf ht hs hu
  let g : Geometry := ⟨Ω,p,q,γ,L,0⟩
  have hshape : g.curve = range γ := he.symm.trans hγ.symm
  have hpos (y : ℝ) : 0 < g.κ y :=
    hg (γ y) (show γ y ∈ g.curve by rw [hshape];exact mem_range_self _)
  have h : Arc.Frame g :=
    ⟨ho,hq,hz,hi,hshape,hL,hsm,hper,hangle,hunit,hpos⟩
  obtain ⟨R,_,hr⟩ := h.radius
  exact ⟨{g with r₀ := R/2},rfl,rfl,rfl,ho,hc,hb,hd,hp,hq,hz,hi,hshape,hL,hsm,hper,
    hangle,fun y => ⟨hunit y,hpos y⟩,hr⟩

end Tangential
