module
public import Proofs.Neumann.Finish

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S O : Set Pt} {b : Jet} {u F r s t : Field} {c : Shear}

structure Polynomial (S : Set Pt) (b : Jet) (F r s t : Field) : Prop where
  free : ContDiffOn ℝ ∞ r (closure S)
  linear : ContDiffOn ℝ ∞ s (closure S)
  quadratic : ContDiffOn ℝ ∞ t (closure S)
  eq : F =ᵐ[μ S] poly r s t b.1

lemma poly_congr {v : Field} (r s t : Field) (he : u =ᵐ[μ S] v) :
    poly r s t u =ᵐ[μ S] poly r s t v := by
  filter_upwards [he] with p hp
  simp only [poly,Pi.mul_apply,Pi.add_apply,hp]

lemma Patch.ae {v : Field} (h : Patch S c O) (hs : IsOpen S) (he : u =ᵐ[μ S] v) :
    u ∘ c.φ =ᵐ[μ (Flat.side O)] v ∘ c.φ :=
  ae_restrict_of_ae_restrict_of_subset
    (show Flat.side O ⊆ c.dom S from fun _ hz => (h.inside _ hz.2).mpr hz.1)
    (he.comp_tendsto (c.mapped hs).quasiMeasurePreserving.tendsto_ae)

lemma Patch.law (h : Patch S c O) (hs : IsOpen S) (hl : Polynomial S b F r s t) :
    Flat.Law O (c.lift b).1 (F ∘ c.φ) (r ∘ c.φ) (s ∘ c.φ) (t ∘ c.φ) :=
  ⟨hl.free.comp c.direct.contDiffOn h.rim_map,hl.linear.comp c.direct.contDiffOn h.rim_map,
    hl.quadratic.comp c.direct.contDiffOn h.rim_map,h.ae hs hl.eq⟩

lemma eq_on_rim {v : Field} (ho : IsOpen O) (hu : ContinuousOn u (Flat.rim O))
    (hv : ContinuousOn v (Flat.rim O)) (he : u =ᵐ[μ (Flat.side O)] v) :
    EqOn u v (Flat.rim O) := by
  have hi := Flat.side_sub O
  have hh := Flat.pointwise (Flat.side_open ho) he (hu.mono hi) (hv.mono hi)
  intro p hp
  have := mem_closure_iff_nhdsWithin_neBot.mp (Flat.rim_closure ho hp)
  exact tendsto_nhds_unique_of_eventuallyEq ((hu p hp).mono hi)
    ((hv p hp).mono hi) (eventually_mem_nhdsWithin.mono fun _ h => hh h)

lemma Patch.local_smooth (h : Patch S c O) (hs : IsOpen S)
    (hb : HOne S b) (hf : L S F) (he : equation S b F) (hl : Polynomial S b F r s t)
    (hu : ContinuousOn u (closure S)) (hi : b.1 =ᵐ[μ S] u) {p : Pt} (hp : p ∈ O) :
    ∃ P : Set Pt, Patch S c P ∧ p ∈ P ∧ ContDiffOn ℝ ∞ (u ∘ c.φ) (Flat.rim P) ∧
      ∀ s : ℝ, (s,0) ∈ P →
        fderivWithin ℝ (u ∘ c.φ) (Flat.rim P) (s,0)
          (-c.a (s,0),1+(c.a (s,0))^2) = 0 := by
  obtain ⟨P,hP,hm,hsub,U,hU,hs',hwall⟩ :=
    (h.data hs hb hf he).smooth_near (h.law hs hl) hp
  have hp' := h.smaller hP hsub
  have hi' := eq_on_rim hP (hu.comp c.φ.continuous.continuousOn hp'.rim_map)
    hs'.continuousOn ((hp'.ae hs hi).symm.trans hU)
  refine ⟨P,hp',hm,hs'.congr (fun _ => @hi' _),fun s hs₀ => ?_⟩
  have hm : (s,0) ∈ Flat.rim P := ⟨by rw [Flat.closure_D];exact le_refl (0:ℝ),hs₀⟩
  have hd := (hs'.differentiableOn (by simp) _ hm).hasFDerivWithinAt.congr hi' (hi' hm)
  rw [hd.fderivWithin (Flat.unique_rim hP _ hm)]
  exact hwall s hs₀

lemma Patch.smooth_back (h : Patch S c O) (hu : ContDiffOn ℝ ∞ (u ∘ c.φ) (Flat.rim O))
    {z : Pt} (hz : z ∈ closure S) (hp : c.φ.symm z ∈ O) :
    ContDiffWithinAt ℝ ∞ u (closure S) z := by
  have he := hu.comp c.back.contDiffOn h.back_map
  rw [show (u ∘ c.φ) ∘ c.φ.symm = u from funext fun p => congrArg u (c.φ.apply_symm_apply _)] at he
  exact (he z ⟨hz,hp⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((h.opened.preimage c.φ.symm.continuous).mem_nhds hp)))

end Tangential.Wall
