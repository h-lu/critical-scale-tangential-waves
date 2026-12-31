module
public import Proofs.Boundary.Approx

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u F : Field} (h : Domain S)
include h

lemma Domain.reader_classical (hu : Classical S u) (hn : Neumann S u)
    (hc : ContinuousOn F (closure S)) (he : ∀ x ∈ S, -lap u x + u x = F x) :
    h.reader (h.includeMass (restrict hc)) = restrict hu.1.continuousOn := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp h.compact
  let P : Set (Space S) := {r | dist (h.reader (h.includeMass r)) (restrict hu.1.continuousOn)
    ≤ dist r (restrict hc)}
  have hp : IsClosed P := isClosed_le ((h.reader.continuous.comp h.include_cont).dist
    continuous_const) (continuous_id.dist continuous_const)
  have hd : ∀ r : Space S, (∃ f : Field, ∃ hf : ContDiff ℝ ∞ f,
      r = restrict hf.continuous.continuousOn) → r ∈ P := by
    rintro _ ⟨f,hf,rfl⟩
    let r : Space S := restrict hf.continuous.continuousOn
    obtain ⟨v,hv,hs,hm,he'⟩ := h.inverse_smooth hf.contDiffOn (h.ae_restrict hf.continuous.continuousOn)
    change dist (h.reader (h.includeMass r)) _ ≤ dist r (restrict hc)
    rw [h.reader_eq hs.continuousOn hv.val,ContinuousMap.dist_le dist_nonneg]
    have hb := h.estimate (classical_of_smooth hs) hu hm hn (b:=dist r (restrict hc))
      (fun x hx => by
        rw [he' x hx,he x hx]
        exact (show dist (r ⟨x,subset_closure hx⟩) (restrict hc ⟨x,subset_closure hx⟩) ≤ _ from
          ContinuousMap.dist_apply_le_dist _))
    intro x
    rw [Real.dist_eq]
    exact hb _ x.2
  have hr : restrict hc ∈ P := closure_minimal (fun r => hd r) hp (smooth_dense (restrict hc))
  exact dist_eq_zero.mp (le_antisymm (by simpa only [P,mem_ofPred_eq,dist_self] using hr) dist_nonneg)

lemma Domain.classical_inverse (hu : Classical S u) (hn : Neumann S u)
    (hc : ContinuousOn F (closure S)) (he : ∀ x ∈ S, -lap u x + u x = F x)
    {f : H S} (hf : ⇑f =ᵐ[μ S] F) :
    Rep (inverse S f) (jet u) := by
  have he' := h.reader_classical hu hn hc he
  rw [show h.includeMass (restrict hc) = f from Lp.ext ((h.ae_restrict hc).trans hf.symm)] at he'
  refine rep_jet h.opened (hu.1.mono subset_closure) ?_
  rw [← h.readL_eq]
  change ⇑(h.includeMass (h.reader f)) =ᵐ[μ S] u
  rw [he']
  exact h.ae_restrict _

lemma Domain.classical_weak (hu : Classical S u) (hn : Neumann S u)
    (hc : ContinuousOn F (closure S)) (he : ∀ x ∈ S, -lap u x = F x) :
    HOne S (jet u) ∧ equation S (jet u) F := by
  let f := h.includeMass (restrict (hc.add hu.1.continuousOn))
  have hf : ⇑f =ᵐ[μ S] F+u := h.ae_restrict _
  have hv := h.classical_inverse hu hn (hc.add hu.1.continuousOn)
    (fun x hx => by rw [he _ hx,Pi.add_apply]) hf
  have hg : ⇑(f-J S (inverse S f)) =ᵐ[μ S] F := by
    have hh : ⇑(J S (inverse S f)) =ᵐ[μ S] u := hv.val
    simpa only [add_sub_cancel_right] using (Lp.coeFn_sub ..).trans (hf.sub hh)
  exact ⟨hv.form,(poisson_iff hv hg).mp (inverse_poisson f)⟩

end Tangential.Wall
